import Langlands.Endoscopy.SimultaneousTransfer.SourcePatching
import Langlands.Endoscopy.SimultaneousTransfer.StableCutoff
import Langlands.Endoscopy.Weighted.OrbitalSupportProof

/-! # Prescribed support on the invariant and auxiliary stable test quotients -/

noncomputable section
open Filter Topology Set
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.GeometricTransfer

open SimultaneousTransfer Weighted Weighted.OrbitalGerm
open Langlands.GroupScheme HarmonicAnalysis
open scoped SimultaneousTransfer.PointInstances

universe u v w z

/-- Test and regular parameters with common clopen cutoffs. Only the image of the
nonzero locus in the parameter space is required to be compact. -/
structure ClopenTests (A : Tests.{u,v}) (X : Type w) (T : Type z) [TopologicalSpace T] where
  fn : A.Test →ₗ[ℂ] (X → ℂ)
  inj : Function.Injective fn
  point : X → T
  index : A.Index → T
  compact : ∀ f, IsCompact (point '' Function.support (fn f))
  cut : ∀ {U : Set T}, IsClopen U → A.Test → A.Test
  cut_fn : ∀ {U : Set T} (h : IsClopen U) f, fn (cut h f) = (point ⁻¹' U).indicator (fn f)
  cut_orbital : ∀ {U : Set T} (h : IsClopen U) f i [Decidable (index i ∈ U)],
    A.orbital i (cut h f) = if index i ∈ U then A.orbital i f else 0

namespace ClopenTests
variable {A : Tests.{u,v}} {X : Type w} {T : Type z} [TopologicalSpace T]
    (P : ClopenTests A X T) {U : Set T} (h : IsClopen U)

def cutLinear : A.Test →ₗ[ℂ] A.Test where
  toFun := P.cut h
  map_add' f g := by
    apply P.inj
    rw [P.cut_fn, map_add, map_add, P.cut_fn, P.cut_fn]
    funext x
    by_cases hx : P.point x ∈ U <;> simp [hx]
  map_smul' c f := by
    apply P.inj
    simp only [P.cut_fn, map_smul, RingHom.id_apply]
    funext x
    by_cases hx : P.point x ∈ U <;> simp [hx]

/-- The action of a clopen indicator on the orbital quotient. -/
def project : A.Q →ₗ[ℂ] A.Q := by
  classical
  refine A.kernel.liftQ (A.classOf.comp (P.cutLinear h)) ?_
  intro f hf
  change A.classOf (P.cut h f) = 0
  apply (orbitalQuotient A).2
  intro i
  rw [map_zero]
  change A.orbital i (P.cut h f) = 0
  rw [P.cut_orbital]
  split
  · exact (Submodule.mem_iInf _).mp hf i
  · rfl

theorem project_classOf (f : A.Test) :
    P.project h (A.classOf f) = A.classOf (P.cut h f) := rfl

theorem eval_project (q : A.Q) (i : A.Index) [Decidable (P.index i ∈ U)] :
    A.eval i (P.project h q) = if P.index i ∈ U then A.eval i q else 0 := by
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective q
  exact P.cut_orbital h f i

/-- Vanishing near each parameter in `S` in regular orbital coordinates. -/
def away (S : Set T) : Submodule ℂ A.Q := ⨅ c ∈ S, vanishing A (classFilter P.index c)

/-- Support of the pullback distribution, imposed on the underlying functions. -/
def supported (S : Set T) : Submodule ℂ (Dist A) where
  carrier := {δ | ∀ f, (∀ x, P.point x ∈ S → P.fn f x = 0) → δ (A.classOf f) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro δ ε hδ hε f hf
    rw [LinearMap.add_apply, hδ f hf, hε f hf, add_zero]
  smul_mem' := by
    intro a δ hδ f hf
    rw [LinearMap.smul_apply, hδ f hf, smul_zero]

theorem supported_empty : P.supported ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro δ hδ
  rw [Submodule.mem_bot]
  apply LinearMap.ext
  intro q
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective q
  exact hδ f (fun _ hx => False.elim hx)

variable [ZeroDimensionalSpace T] {S : Set T}

theorem mem_away_iff (hS : S.Finite) (q : A.Q) : q ∈ P.away S ↔
    ∃ (V : Set T) (hv : IsClopen V), S ⊆ V ∧ P.project hv q = 0 := by
  classical
  constructor
  · intro hq
    have localZero : ∀ c ∈ S, ∃ V : Set T, IsClopen V ∧ c ∈ V ∧
        ∀ i, P.index i ∈ V → A.eval i q = 0 := by
      intro c hc
      have hz : q ∈ vanishing A (classFilter P.index c) :=
        (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hq c) hc
      obtain ⟨W, hw, hs⟩ := mem_comap.mp hz
      obtain ⟨V, hv, hcv, hvw⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp hw
      exact ⟨V, hv, hcv, fun i hi => hs (hvw hi)⟩
    choose! V hv hcv hz using localZero
    refine ⟨⋃ c ∈ S, V c, hS.isClopen_biUnion hv, fun c hc => mem_biUnion hc (hcv c hc), ?_⟩
    apply (orbitalQuotient A).2
    intro i
    rw [P.eval_project, map_zero]
    split
    · next hi =>
      obtain ⟨c, hc, hci⟩ := mem_iUnion₂.mp hi
      exact hz c hc i hci
    · rfl
  · rintro ⟨V, hv, hs, hz⟩
    simp only [away, Submodule.mem_iInf]
    intro c hc
    change ∀ᶠ i in classFilter P.index c, A.eval i q = 0
    filter_upwards [preimage_mem_comap (m := P.index) (hv.isOpen.mem_nhds (hs hc))] with i hi
    have he := P.eval_project hv q i
    rwa [ite_eq_left (show P.index i ∈ V from hi), hz, map_zero, eq_comm] at he

/-- Cutoff of a representative away from the indicated fibers. -/
theorem lift_away (hS : S.Finite) {q : A.Q} (hq : q ∈ P.away S) :
    ∃ f, (∀ x, P.point x ∈ S → P.fn f x = 0) ∧ A.classOf f = q := by
  obtain ⟨V, hv, hs, hz⟩ := (P.mem_away_iff hS q).mp hq
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective q
  refine ⟨f - P.cut hv f, ?_, ?_⟩
  · intro x hx
    rw [map_sub, Pi.sub_apply, P.cut_fn, indicator_of_mem (show x ∈ P.point ⁻¹' V from hs hx), sub_self]
  · change P.project hv (A.classOf f) = 0 at hz
    rw [map_sub, ← P.project_classOf, hz, sub_zero]
    rfl

variable [T2Space T]

theorem classOf_mem_away {f : A.Test} (hf : ∀ x, P.point x ∈ S → P.fn f x = 0) :
    A.classOf f ∈ P.away S := by
  classical
  simp only [away, Submodule.mem_iInf]
  intro c hc
  have hn : c ∈ (P.point '' Function.support (P.fn f))ᶜ := by
    rintro ⟨x, hx, rfl⟩
    exact hx (hf x hc)
  obtain ⟨V, hv, hcV, hV⟩ := exists_isClopen_mem_of_isOpen
    (P.compact f).isClosed.isOpen_compl hn
  have hz : P.cut hv f = 0 := by
    apply P.inj
    rw [P.cut_fn, map_zero]
    funext x
    by_cases hx : P.point x ∈ V
    · rw [indicator_of_mem (show x ∈ P.point ⁻¹' V from hx)]
      exact not_ne_iff.mp fun ne => hV hx ⟨x, ne, rfl⟩
    · exact indicator_of_notMem (show x ∉ P.point ⁻¹' V from hx) _
  change ∀ᶠ i in classFilter P.index c, A.eval i (A.classOf f) = 0
  filter_upwards [preimage_mem_comap (m := P.index) (hv.isOpen.mem_nhds hcV)] with i hi
  change A.orbital i f = 0
  have he := P.cut_orbital hv f i
  rwa [ite_eq_left (show P.index i ∈ V from hi), hz, map_zero, eq_comm] at he

theorem supported_eq_annihilator (hS : S.Finite) :
    P.supported S = (P.away S).dualAnnihilator := by
  ext δ
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro hδ q hq
    obtain ⟨f, hf, rfl⟩ := P.lift_away hS hq
    exact hδ f hf
  · exact fun hδ f hf => hδ _ (P.classOf_mem_away hf)

theorem supported_eq_sum (hS : S.Finite) :
    P.supported S = ⨆ c ∈ S, geometricAt A (classFilter P.index c) := by
  rw [P.supported_eq_annihilator hS, iSup_geometricAt hS]
  rfl

end ClopenTests

open Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  {T : Type z} [TopologicalSpace T] {D : Source α} {B : Stable E}

/-- Cutoffs for the character-weighted twisted quotient. -/
def sourceTests (d : D.Converges) (C : OrbitParameter α T) :
    ClopenTests (D.tests d) (rationalPoints G) T where
  fn := (schwartzBruhatSubmodule (rationalPoints G)).subtype
  inj := Subtype.val_injective
  point := C.value
  index := fun i : Regular α => C.value i.val
  compact f := (Hecke.TestFunction.isCompact_support f).image C.continuous
  cut h f := (C.pull h).cut f
  cut_fn _ _ := rfl
  cut_orbital h f i dec := by
    let _ : Decidable (i.val ∈ (C.pull h).carrier) := dec
    exact (C.pull h).normalized d i f

omit [IsAffineHom H.X.hom] in
/-- The projected nonzero locus is compact. Equivariance makes it saturated
upstairs, so the quotient topology gives closedness downstairs. -/
theorem projectedSupport (B : Stable E) (f : E.testSpace B.χ) :
    IsCompact (E.project '' Function.support f.val) := by
  obtain ⟨K, hc, hb⟩ := f.property.2.2
  refine hc.of_isClosed_subset ?_ (image_subset_iff.mpr fun x hx => hb x hx)
  have hπ : IsOpenQuotientMap E.project :=
    ⟨B.action.surjective, continuous_rationalPointMap F E.π.hom.hom, B.action.openMap⟩
  apply hπ.isQuotientMap.isCoinducing.isClosed_preimage.mp
  have hs : E.project ⁻¹' (E.project '' Function.support f.val) = Function.support f.val := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro x ⟨y, hy, he⟩
    have hk : y * x⁻¹ ∈ E.project.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    rw [B.action.kernel] at hk
    obtain ⟨c, hc⟩ := hk
    have hcx : E.includeCenter c * x = y := by rw [hc, inv_mul_cancel_right]
    intro hx
    apply hy
    rw [← hcx, f.property.2.1, hx, mul_zero]
  rw [hs]
  exact (f.property.1.isOpen_fiber 0).isClosed_compl

/-- Auxiliary tests upstairs with support parameter read downstairs. -/
def stableTests (b : B.Converges) (C : StableParameter E T) :
    ClopenTests (B.tests b) (rationalPoints J) T where
  fn := (E.testSpace B.χ).subtype
  inj := Subtype.val_injective
  point := C.value ∘ E.project
  index := fun i : Regular φ => C.value (E.project i.val)
  compact f := by
    rw [Set.image_comp]
    exact (projectedSupport B f).image C.continuous
  cut h f := C.cut (S := B) h f
  cut_fn _ _ := rfl
  cut_orbital h f i _ := C.orbital b h f i

variable [T2Space T] [ZeroDimensionalSpace T] {S : Set T}

theorem source_support (d : D.Converges) (C : OrbitParameter α T) (hS : S.Finite)
    (δ : Dist (D.tests d)) :
    δ ∈ (⨆ c ∈ S, geometricAt (D.tests d) (classFilter (fun i : Regular α => C.value i.val) c)) ↔
      δ.comp (D.tests d).classOf ∈ Distribution.supportedOn (C.value ⁻¹' S) := by
  exact iff_of_eq (congrArg (fun W => δ ∈ W) ((sourceTests d C).supported_eq_sum hS).symm)

theorem stable_support (b : B.Converges) (C : StableParameter E T) (hS : S.Finite)
    (δ : Dist (B.tests b)) :
    δ ∈ (⨆ c ∈ S, geometricAt (B.tests b)
      (classFilter (fun i : Regular φ => C.value (E.project i.val)) c)) ↔
      ∀ f : E.testSpace B.χ, (∀ x, C.value (E.project x) ∈ S → f.val x = 0) →
        δ ((B.tests b).classOf f) = 0 := by
  exact iff_of_eq (congrArg (fun W => δ ∈ W) ((stableTests b C).supported_eq_sum hS).symm)

end Langlands.Endoscopy.GeometricTransfer
