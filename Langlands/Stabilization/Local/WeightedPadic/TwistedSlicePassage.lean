import Langlands.Stabilization.Local.WeightedPadic.TwistedSliceGeometry
import Langlands.Stabilization.Local.WeightedPadic.TwistedSlicePrincipal
import Langlands.Stabilization.Local.WeightedPadic.TwistedSliceVariation
import Langlands.Stabilization.Local.WeightedPadic.TwistedSliceRow
import Langlands.HarmonicAnalysis.Distribution.ClosedRestrictionProof

/-! # Regular comparison and singular factorization through a common slice -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Topology MulAction
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic.SliceTopology
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Endoscopy.Weighted.RationalLie (Space)
open Endoscopy.GeometricTransfer AdjointDescent Distribution SchwartzBruhat Hecke.TestFunction
open scoped Endoscopy.SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie
open scoped Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances
set_option maxHeartbeats 1500000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- One correspondence on distributions for every orbit in a chart piece. -/
structure Passage (M : SourceSpace F) (A : Datum F) [IsAffine A.G.X.left]
    (s : rationalPoints M.G) (j : A.G ⟶ M.G) (P : Piece ((rationalTwist M.α).centralizer s) j) where
  le : (rationalPoints.map j).range ≤ (rationalTwist M.α).centralizer s
  χ : ∀ g, A.χ g = M.D.ω (rationalPoints.map j g)
  β : (rationalTwist M.α).centralizer s → P.U ≃ₜ P.U
  Q : SchwartzBruhat (rationalPoints M.G) →ₗ[ℂ] SchwartzBruhat P.U
  equiv : ∀ c y, P.e (β c y) = c.val * P.e y * c.val⁻¹
  op : IsOpenMap fun q : rationalPoints M.G × P.U =>
    (rationalTwist M.α).conj q.1 (P.e q.2 * s)
  descent : ∀ y : P.U,
    let upstairs := fun T : Distribution (rationalPoints M.G) =>
      T ∈ supportedOn (range fun g => (rationalTwist M.α).conj g (P.e y * s)) ∧
        ∀ g, pushforward (BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g)
          T = (M.D.ω g : ℂ) • T
    let downstairs := fun S : Distribution P.U =>
      S ∈ supportedOn (range fun c => β c y) ∧
        ∀ c ∈ (rationalPoints.map j).range.subgroupOf ((rationalTwist M.α).centralizer s),
          pushforward (β c) S = (M.D.ω c.val : ℂ) • S
    (∀ S, downstairs S → upstairs (S.comp Q)) ∧
    (∀ T, upstairs T → ∃ S, downstairs S ∧ T = S.comp Q)

namespace Passage
variable {M : SourceSpace F} {A : Datum F} [IsAffine A.G.X.left]
  {s : rationalPoints M.G} {j : A.G ⟶ M.G} {P : Piece ((rationalTwist M.α).centralizer s) j}
  (D : Passage M A s j P)

private theorem beta_action (g : rationalPoints A.G)
    (c : (rationalTwist M.α).centralizer s) (hc : rationalPoints.map j g = c.val) (y : P.U) :
    (D.β c y).val = g • y.val := by
  obtain ⟨z, hz, he⟩ := P.equiv g y
  have eq : D.β c y = z := P.embedding.injective (by rw [D.equiv, he, hc])
  rw [eq, hz]

omit [IsAffine A.G.X.left] in
private theorem stable_iff (P : Piece ((rationalTwist M.α).centralizer s) j)
    (g : rationalPoints A.G) (x : Space A.G) : g • x ∈ P.U ↔ x ∈ P.U := by
  have h (a : rationalPoints A.G) (y : Space A.G) (hy : y ∈ P.U) : a • y ∈ P.U := by
    obtain ⟨z,hz,_⟩ := P.equiv a ⟨y,hy⟩
    exact hz ▸ z.property
  exact ⟨fun hx => by simpa only [inv_smul_smul] using h g⁻¹ _ hx, h g x⟩

variable [T2Space (Space A.G)]

/-- Extend the test from the chart to the full Lie algebra. -/
def full : SchwartzBruhat (rationalPoints M.G) →ₗ[ℂ] SchwartzBruhat (Space A.G) :=
  (extendZero P.clopen.isOpen).comp D.Q

private theorem good (hu : AdmissibleCharacter M) [CharZero F] (y : P.U)
    (b : rationalPoints M.G) (hb : Nonempty (RegularModel M.α ((rationalTwist M.α).conj b (P.e y * s))))
    (T : Distribution (Space A.G)) (hs : T ∈ supportedOn (orbit (rationalPoints A.G) y.val))
    (hc : ∀ g : rationalPoints A.G, ∀ f h : SchwartzBruhat (Space A.G), (∀ z, h z = f (g • z)) →
      T h = (A.χ g : ℂ) * T f) :
    ∃ (p : Regular M.α) (c : ℂ), T.comp D.full = c • M.D.normalized M.d p := by
  let E := extendZero P.clopen.isOpen
  have hS : T.comp E ∈ supportedOn (range fun c => D.β c y) := by
    intro f hf
    apply hs
    rintro _ ⟨g,rfl⟩
    let c : (rationalTwist M.α).centralizer s := ⟨_,D.le ⟨g,rfl⟩⟩
    change E f (g • y.val) = 0
    rw [← D.beta_action g c rfl y]
    exact (extendZero_apply_subtype P.clopen.isOpen f (D.β c y)).trans (hf _ ⟨c,rfl⟩)
  have hcov : ∀ c ∈ (rationalPoints.map j).range.subgroupOf ((rationalTwist M.α).centralizer s),
      pushforward (D.β c) (T.comp E) = (M.D.ω c.val : ℂ) • T.comp E := by
    intro c hc'
    obtain ⟨g, hg⟩ := (show c.val ∈ (rationalPoints.map j).range from hc')
    ext f
    change T (E (pullback (D.β c) f)) = (M.D.ω c.val : ℂ) * T (E f)
    rw [← hg, ← D.χ]
    apply hc
    intro z
    by_cases hz : z ∈ P.U
    · rw [show g • z = (D.β c ⟨z,hz⟩).val from (D.beta_action g c hg ⟨z,hz⟩).symm]
      exact (extendZero_apply_of_mem P.clopen.isOpen (pullback (D.β c) f) hz).trans
        (extendZero_apply_subtype P.clopen.isOpen f (D.β c ⟨z,hz⟩)).symm
    · exact (extendZero_apply_of_not_mem P.clopen.isOpen (pullback (D.β c) f) hz).trans
        (extendZero_apply_of_not_mem P.clopen.isOpen f (mt (stable_iff P g z).mp hz)).symm
  obtain ⟨hs', hc'⟩ := (D.descent y).1 _ ⟨hS,hcov⟩
  let p : Regular M.α := ⟨_,hb⟩
  refine ⟨p, regular_row M hu p _ ?_ hc'⟩
  intro f hf
  apply hs'
  rintro _ ⟨g,rfl⟩
  exact hf _ ⟨b⁻¹ * g, by
    change (rationalTwist M.α).conj _ ((rationalTwist M.α).conj b _) = _
    rw [← TwistedSpace.conj_mul, mul_inv_cancel_left]⟩

theorem comparison [CharZero F] (hu : AdmissibleCharacter M)
    (S : Distribution A.V) (hs : A.RegularForm S)
    (W : Finset (SchwartzBruhat (rationalPoints M.G))) :
    ∃ (p : Regular M.α) (c : ℂ),
      ∀ f ∈ W, S (restrictClosed (derived_closed A) (D.full f)) = c * M.D.normalized M.d p f := by
  refine dense_comparison M A D.full ?_ S hs W
  rw [dense_iff_inter_open]
  rintro V hV ⟨x,hx⟩
  by_cases hxU : x ∈ P.U
  · let π := fun q : rationalPoints M.G × P.U => (rationalTwist M.α).conj q.1 (P.e q.2 * s)
    have ho : IsOpen (π '' (univ ×ˢ (Subtype.val ⁻¹' V))) :=
      D.op _ (isOpen_univ.prod (hV.preimage continuous_subtype_val))
    obtain ⟨_, ⟨⟨b,y⟩,⟨_,hy⟩,rfl⟩,hb⟩ := dense_iff_inter_open.mp (dense_regular M) _ ho
      ⟨π (1,⟨x,hxU⟩), (1,⟨x,hxU⟩), ⟨trivial,hx⟩, rfl⟩
    exact ⟨y.val, hy, D.good hu y b hb⟩
  · obtain ⟨z,hz⟩ := (dense_regular M).nonempty
    refine ⟨x,hx,fun T hT _ => ⟨⟨z,hz⟩,0,?_⟩⟩
    rw [zero_smul]
    ext f
    apply hT
    rintro _ ⟨g,rfl⟩
    exact extendZero_apply_of_not_mem P.clopen.isOpen _ (mt (stable_iff P g x).mp hxU)

omit [T2Space (Space A.G)] in
private theorem null (y : P.U) (hy : P.e y ∈ (rationalTwist M.α).centralizer s)
    (hu : unipotentPoint (P.e y)) (c : (rationalTwist M.α).centralizer s) :
    ∃ v : A.V, v ∈ A.cone ∧ (D.β c y).val = v.val := by
  have hz : P.e (D.β c y) ∈ (rationalTwist M.α).centralizer s := by
    rw [D.equiv]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ c.property hy) (Subgroup.inv_mem _ c.property)
  have hz' : unipotentPoint (P.e (D.β c y)) := by rw [D.equiv]; exact hu.conj c.val
  obtain ⟨z, he, hd, hn⟩ := P.unipotent _ hz hz'
  exact ⟨⟨z.val,hd⟩, hn, congrArg Subtype.val (P.embedding.injective he.symm)⟩

/-- The very same test map, followed by restriction to the derived subalgebra,
factors every covariant form on the singular orbit. -/
theorem factor {u : rationalPoints M.G} (hu : u ∈ (rationalTwist M.α).centralizer s)
    (hu' : unipotentPoint u)
    (T : Distribution (rationalPoints M.G))
    (hs : T ∈ supportedOn (range fun g => (rationalTwist M.α).conj g (u * s)))
    (hc : ∀ (g : rationalPoints M.G) (f : SchwartzBruhat (rationalPoints M.G)),
      T (pullback (BaseChange.twistedConjugationHomeomorph (rationalPoints.map M.α.hom) g) f) =
        (M.D.ω g : ℂ) * T f) :
    ∃ S ∈ supportedOn A.cone, A.Covariant S ∧
      T = S.comp ((restrictClosed (derived_closed A)).comp D.full) := by
  obtain ⟨y,rfl,_,_⟩ := P.unipotent u hu hu'
  obtain ⟨L, ⟨hL,hcov⟩, rfl⟩ := (D.descent y).2 T ⟨hs,fun g => LinearMap.ext (hc g)⟩
  let R := restrictClosed P.clopen.isClosed
  let Z : Set (Space A.G) := LieAlgebra.derivedSeries F (Space A.G) 1
  have hZ : IsClosed Z := derived_closed A
  have hs' : L.comp R ∈ supportedOn Z := by
    intro f hf
    apply hL
    rintro _ ⟨c,rfl⟩
    obtain ⟨v,_,hv⟩ := D.null y hu hu' c
    exact hf _ (show (D.β c y).val ∈ Z from hv.symm ▸ (show v.val ∈ Z from v.property))
  have : LocallyCompactSpace (Space A.G) := (LieKernel.space_t2_locallyCompact (G := A.G)).2
  have := disconnected_lie A.G
  let S : Distribution A.V := (closedPushforwardSupportedEquiv hZ).symm ⟨L.comp R,hs'⟩
  let r := restrictClosed (derived_closed A)
  have hS (f : SchwartzBruhat (Space A.G)) : S (r f) = L (R f) :=
    closedPushforwardSupportedEquiv_symm_apply_restrictClosed hZ ⟨L.comp R,hs'⟩ f
  have surj : Function.Surjective r := closedRestrictionSurjective _ Z hZ
  refine ⟨S,?_,?_,?_⟩
  · intro f hf
    obtain ⟨k,rfl⟩ := surj f
    rw [hS]
    apply hL
    rintro _ ⟨c,rfl⟩
    obtain ⟨v, hn, hv⟩ := D.null y hu hu' c
    exact (congrArg k.val hv).trans (hf v hn)
  · intro g f h hh
    obtain ⟨k,rfl⟩ := surj f
    have := Endoscopy.Weighted.RationalLie.adjoint_continuous A.G
    let k' := pullback (Homeomorph.smul g) k
    have he : h = r k' := by
      ext v
      exact hh v
    let c : (rationalTwist M.α).centralizer s := ⟨_,D.le ⟨g,rfl⟩⟩
    have he' : R k' = pullback (D.β c) (R k) := by
      ext z
      exact congrArg k.val (D.beta_action g c rfl z).symm
    rw [he,hS,hS,he',D.χ]
    exact LinearMap.congr_fun (hcov c ⟨g,rfl⟩) (R k)
  · ext f
    change L (D.Q f) = S (r (D.full f))
    rw [hS]
    apply congrArg L
    ext z
    exact (extendZero_apply_subtype P.clopen.isOpen (D.Q f) z).symm

end Passage
end Langlands.Stabilization.Local.WeightedPadic.SliceTopology
