import Langlands.Shimura.LevelHeckeIrreducible
import Langlands.Shimura.LevelHeckeScalarExtension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom

/-! # Absolute irreducibility and the action of the algebraic level Hecke algebra -/

noncomputable section

set_option autoImplicit false

open Langlands.Cohomology (baseChangeRepresentation isSmooth_baseChangeRepresentation)
open scoped TensorProduct

namespace Langlands.Shimura.LevelHecke

/-- An algebra acting on a finite-dimensional simple module over an algebraically closed field surjects onto its endomorphisms. -/
theorem surjective_action_of_simple_of_isAlgClosed
    {k A P : Type*} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A] [AddCommGroup P]
    [Module k P] [Module A P] [IsScalarTower k A P] [IsSimpleModule A P] [Module.Finite k P] :
    Function.Surjective (Algebra.lsmul k k P (A := A)) := by
  classical
  intro f
  let F : Module.End (Module.End A P) P :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun g x => by
        obtain ⟨r, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 g
        change f (r • x) = r • f x
        exact f.map_smul r x }
  let b := Module.finBasis k P
  obtain ⟨a, ha⟩ := jacobson_density F (Finset.univ.image b)
  refine ⟨a, b.ext fun i => ?_⟩
  exact (ha (b i) (Finset.mem_image_of_mem b (Finset.mem_univ i))).symm

private theorem surjective_of_span_comp_of_isBaseChange
    {k M D P Q : Type*} [Field k] [Field M] [Algebra k M] [AddCommGroup D] [Module k D]
    [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q] [Module M Q] [IsScalarTower k M Q]
    (f : D →ₗ[k] P) {ι : P →ₗ[k] Q} (j : IsBaseChange M ι)
    (h : Submodule.span M (Set.range (ι ∘ f)) = ⊤) : Function.Surjective f := by
  let F := j.equiv.toLinearMap.comp (f.baseChange M)
  have hle : Submodule.span M (Set.range (ι ∘ f)) ≤ LinearMap.range F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ[k] x, by simp [F, IsBaseChange.equiv_tmul]⟩
  rw [h] at hle
  have hF := LinearMap.range_eq_top.mp (top_unique hle)
  apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k M f).mp
  intro w
  obtain ⟨x, hx⟩ := hF (j.equiv w)
  exact ⟨x, j.equiv.injective hx⟩

private theorem surjective_of_spanning_extension
    {k M D E P Q : Type*} [Field k] [Field M] [Algebra k M] [AddCommGroup D] [Module k D]
    [AddCommGroup E] [Module M E] [AddCommGroup P] [Module k P]
    [AddCommGroup Q] [Module k Q] [Module M Q] [IsScalarTower k M Q]
    (f : D →ₗ[k] P) (F : E →ₗ[M] Q) (c : D → E)
    {ι : P →ₗ[k] Q} (j : IsBaseChange M ι)
    (hF : Function.Surjective F) (hc : Submodule.span M (Set.range c) = ⊤)
    (h : ∀ a, ι (f a) = F (c a)) : Function.Surjective f := by
  apply surjective_of_span_comp_of_isBaseChange f j
  have he : ι ∘ f = F ∘ c := funext h
  rw [he, Set.range_comp, ← Submodule.map_span, hc, Submodule.map_top, LinearMap.range_eq_top.mpr hF]

section Fixed

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module k V] (K : CompactOpenLevel G)
  (ρ : Representation k G V) (hρ : IsSmooth ρ)

local notation "Vfix" => fixedVectors ρ K.subgroup
local notation "H" => LevelHeckeAlgebra k K.subgroup
local notation "Vfix[" L "]" => fixedVectors (baseChangeRepresentation L ρ) K.subgroup

variable (M : Type*) [Field M] [Algebra k M]

private def fixedVectorsLift : Vfix →ₗ[k] Vfix[M] :=
  (fixedVectorsBaseChangeEquiv M ρ hρ K.subgroup).toLinearMap.restrictScalars k ∘ₗ TensorProduct.mk k M Vfix 1

omit [CharZero k] [IsTopologicalGroup G] in
private theorem fixedVectorsLift_isBaseChange : IsBaseChange M (fixedVectorsLift K ρ hρ M) :=
  .of_equiv (fixedVectorsBaseChangeEquiv M ρ hρ K.subgroup) fun _ => rfl

omit [CharZero k] [IsTopologicalGroup G] in
private theorem fixedVectorsLift_end_act (a : H) :
    (fixedVectorsLift_isBaseChange K ρ hρ M).endHom (Algebra.lsmul k k Vfix a) =
      Algebra.lsmul M M Vfix[M] (changeCoefficientRing K.subgroup (algebraMap k M) a) := by
  apply (fixedVectorsLift_isBaseChange K ρ hρ M).algHom_ext
  intro x
  rw [IsBaseChange.endHom_comp_apply]
  exact fixedVectorsBaseChangeEquiv_hecke (M := M) K.subgroup ρ hρ a (1 ⊗ₜ[k] x)

omit [CharZero k] [IsTopologicalGroup G] in
include hρ in
/-- The nonzero condition on fixed vectors is preserved and reflected by field extension. -/
theorem fixedVectors_baseChange_ne_bot_iff : Vfix[M] ≠ ⊥ ↔ Vfix ≠ ⊥ := by
  rw [← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (fixedVectorsBaseChangeEquiv M ρ hρ K.subgroup).toEquiv.nontrivial_congr.symm.trans
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right k M)

omit [CharZero k] in
include hρ in
private theorem surjective_hecke_action_of_algClosed_extension
    [IsAlgClosed M] [CharZero M] [Module.Finite k Vfix]
    (hirr : Representation.IsIrreducible (baseChangeRepresentation M ρ))
    (hfix : Vfix ≠ ⊥) : Function.Surjective (Algebra.lsmul k k Vfix (A := H)) := by
  have hfixM : Vfix[M] ≠ ⊥ := (fixedVectors_baseChange_ne_bot_iff K ρ hρ M).mpr hfix
  have hsimple : IsSimpleModule (LevelHeckeAlgebra M K.subgroup) Vfix[M] :=
    isSimpleModule_fixedVectors K (baseChangeRepresentation M ρ)
      (isSmooth_baseChangeRepresentation M hρ) hirr hfixM
  have hfin : Module.Finite M Vfix[M] := .equiv (fixedVectorsBaseChangeEquiv M ρ hρ K.subgroup)
  let j := fixedVectorsLift_isBaseChange K ρ hρ M
  let f : H →ₗ[k] Module.End k Vfix := (Algebra.lsmul k k Vfix).toLinearMap
  let F : LevelHeckeAlgebra M K.subgroup →ₗ[M] Module.End M Vfix[M] :=
    (Algebra.lsmul M M Vfix[M]).toLinearMap
  let c : H →+* LevelHeckeAlgebra M K.subgroup := changeCoefficientRing K.subgroup (algebraMap k M)
  have hF : Function.Surjective F := by
    change Function.Surjective (Algebra.lsmul M M Vfix[M] (A := LevelHeckeAlgebra M K.subgroup))
    exact surjective_action_of_simple_of_isAlgClosed (k := M)
      (A := LevelHeckeAlgebra M K.subgroup) (P := Vfix[M])
  have hc : Submodule.span M (Set.range c) = ⊤ := span_range_changeCoefficientRing (algebraMap k M) K
  have hj : IsBaseChange M j.endHom := j.end
  have hcompat (a : H) : j.endHom (f a) = F (c a) :=
    fixedVectorsLift_end_act K ρ hρ M a
  let : AddCommGroup (Module.End M Vfix[M]) :=
    LinearMap.addCommGroup (σ₁₂ := RingHom.id M) (M := Vfix[M]) (N₂ := Vfix[M])
  have h : Function.Surjective f :=
    surjective_of_spanning_extension (ι := j.endHom) f F (fun a => c a) hj hF hc hcompat
  exact fun x => h x

include hρ in
/-- The Hecke action on a finite nonzero fixed space of an absolutely irreducible smooth
representation surjects onto its endomorphism algebra over the coefficient field. -/
theorem surjective_hecke_action_of_absolute [Module.Finite k Vfix]
    (hirr : Representation.IsIrreducible (baseChangeRepresentation (AlgebraicClosure k) ρ))
    (hfix : Vfix ≠ ⊥) : Function.Surjective (Algebra.lsmul k k Vfix (A := H)) :=
  surjective_hecke_action_of_algClosed_extension K ρ hρ (AlgebraicClosure k) hirr hfix

omit [CharZero k] [IsTopologicalGroup G] in
include hρ in
/-- Extending coefficients preserves surjectivity of the action on a finite fixed space. -/
theorem surjective_hecke_action_baseChange [Module.Finite k Vfix]
    (hf : Function.Surjective (Algebra.lsmul k k Vfix (A := H))) :
    Function.Surjective (Algebra.lsmul M M Vfix[M] (A := LevelHeckeAlgebra M K.subgroup)) := by
  let F := (Algebra.lsmul M M Vfix[M] (A := LevelHeckeAlgebra M K.subgroup)).toLinearMap
  change Function.Surjective F
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rintro x -
  induction x using (fixedVectorsLift_isBaseChange K ρ hρ M).end.inductionOn with
  | tmul y =>
    obtain ⟨a, rfl⟩ := hf y
    exact ⟨changeCoefficientRing K.subgroup (algebraMap k M) a,
      (fixedVectorsLift_end_act K ρ hρ M a).symm⟩
  | add y z hy hz => exact add_mem hy hz
  | smul r y hy => exact Submodule.smul_mem (LinearMap.range F) r hy

end Fixed

section Representations

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module k V] (K : CompactOpenLevel G)
  (ρ : Representation k G V)
  (M : Type*) [Field M] [Algebra k M]

omit [CharZero k] [TopologicalSpace G] [IsTopologicalGroup G] K ρ in
private theorem heckeAct_mem_subrepresentation (σ : Representation M G (M ⊗[k] V))
    (W : Subrepresentation σ) (J : Subgroup G) (a : HeckeSpace M J J)
    {v : fixedVectors σ J} (hv : (v : M ⊗[k] V) ∈ W.toSubmodule) :
    (heckeAct σ J J a v : M ⊗[k] V) ∈ W.toSubmodule := by
  rw [heckeAct_apply, Finsupp.sum]
  exact W.toSubmodule.sum_mem fun q _ =>
    W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule (Quotient.out q) hv)

/-- An admissible representation with nonzero compact open fixed vectors that is irreducible
over the algebraic closure is irreducible after any coefficient field extension. -/
theorem isIrreducible_baseChange_of_absolute (hadm : IsAdmissible ρ)
    (hirr : Representation.IsIrreducible (baseChangeRepresentation (AlgebraicClosure k) ρ))
    (hfix : fixedVectors ρ K.subgroup ≠ ⊥) :
    Representation.IsIrreducible (baseChangeRepresentation M ρ) := by
  let σ := baseChangeRepresentation M ρ
  have hσ : IsSmooth σ := isSmooth_baseChangeRepresentation M hadm.1
  have hfixM := (fixedVectors_baseChange_ne_bot_iff K ρ hadm.1 M).2 hfix
  obtain ⟨z, _, hz⟩ := (Submodule.ne_bot_iff _).1 hfixM
  have hne : (⊥ : Subrepresentation σ) ≠ ⊤ := by
    intro hbot
    have h := congrArg Subrepresentation.toSubmodule hbot
    change (⊥ : Submodule M (M ⊗[k] V)) = ⊤ at h
    apply hz
    exact (Submodule.mem_bot M).mp (h.symm ▸ (Submodule.mem_top : z ∈ ⊤))
  refine { toNontrivial := ⟨⊥, ⊤, hne⟩, eq_bot_or_eq_top := ?_ }
  intro W
  by_cases hW : W = ⊥
  · exact Or.inl hW
  right
  have hW' : W.toSubmodule ≠ ⊥ := fun h => hW (Subrepresentation.toSubmodule_injective h)
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hW'
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule = ⊤
  apply top_unique
  intro x _
  obtain ⟨Hv, hHv⟩ := hσ v
  obtain ⟨Hx, hHx⟩ := hσ x
  let J := (K.openSubgroup ⊓ Hv) ⊓ Hx
  have hJK : J ≤ K.openSubgroup := inf_le_left.trans inf_le_left
  have hJv : J ≤ Hv := inf_le_left.trans inf_le_right
  have hJx : J ≤ Hx := inf_le_right
  let L : CompactOpenLevel G := ⟨J, K.isCompact.of_isClosed_subset J.isClosed hJK⟩
  have hvL : v ∈ fixedVectors σ L.subgroup := fun g => hHv ⟨g, hJv g.2⟩
  have hxL : x ∈ fixedVectors σ L.subgroup := fun g => hHx ⟨g, hJx g.2⟩
  let v' : fixedVectors σ L.subgroup := ⟨v, hvL⟩
  let x' : fixedVectors σ L.subgroup := ⟨x, hxL⟩
  have hv' : v' ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  have hfixL : fixedVectors ρ L.subgroup ≠ ⊥ :=
    (fixedVectors_baseChange_ne_bot_iff L ρ hadm.1 M).1
      ((Submodule.ne_bot_iff _).2 ⟨v, hvL, hv0⟩)
  have hfin : Module.Finite k (fixedVectors ρ L.subgroup) := hadm.2 L.openSubgroup
  have hsurj := surjective_hecke_action_baseChange L ρ hadm.1 M
    (surjective_hecke_action_of_absolute L ρ hadm.1 hirr hfixL)
  have : Module.Projective M (fixedVectors σ L.subgroup) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace M (fixedVectors σ L.subgroup : Type _))
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one M hv'
  obtain ⟨a, ha⟩ := hsurj (l.smulRight x')
  have hax : a • v' = x' := by
    have h := LinearMap.congr_fun ha v'
    simpa only [Algebra.lsmul_apply, LinearMap.smulRight_apply, hl, one_smul] using h
  change (x' : M ⊗[k] V) ∈ W.toSubmodule
  rw [← hax]
  exact heckeAct_mem_subrepresentation M σ W L.subgroup a (v := v') hv

/-- Absolute irreducibility gives the full endomorphism algebra on nonzero fixed vectors and
irreducibility of the representation over any coefficient field extension. -/
def LevelHeckeAbsoluteIrreducibilityStatement
    {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup V] [Module k V] (K : CompactOpenLevel G) (ρ : Representation k G V) (M : Type*)
    [Field M] [Algebra k M] : Prop :=
  IsAdmissible ρ →
  Representation.IsIrreducible (baseChangeRepresentation (AlgebraicClosure k) ρ) →
  fixedVectors ρ K.subgroup ≠ ⊥ →
  Function.Surjective
      (Algebra.lsmul k k (fixedVectors ρ K.subgroup) (A := LevelHeckeAlgebra k K.subgroup)) ∧
    Representation.IsIrreducible (baseChangeRepresentation M ρ)

theorem levelHeckeAbsoluteIrreducibility : LevelHeckeAbsoluteIrreducibilityStatement K ρ M := by
  intro hadm hirr hfix
  have : Module.Finite k (fixedVectors ρ K.subgroup) := hadm.2 K.openSubgroup
  exact ⟨surjective_hecke_action_of_absolute K ρ hadm.1 hirr hfix,
    isIrreducible_baseChange_of_absolute K ρ M hadm hirr hfix⟩

end Representations

end Langlands.Shimura.LevelHecke
