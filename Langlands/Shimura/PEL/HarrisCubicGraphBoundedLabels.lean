import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicGraphRankBound
import Langlands.Shimura.PEL.HarrisEndomorphismGraphSectionRank

/-! # Finite polynomial labels for cubic graphs of integral order actions -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Filter

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL

open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.GroupScheme.Cartier

variable {O : Type v} [Ring O] [Module.Finite ℤ O]

private def cubicGraphRankBound (g d : ℕ) (b bStar : O) (k : ℕ) : ℕ :=
  integralOrderIsogenyMultiplier (1 + bStar * b) ^ (2 * g) *
    ((6 * k) ^ (2 * g) * d ^ 2)

/-- Polynomial labels of degree at most `g` with bounded integral values
at the first `g + 1` positive integers. -/
def cubicGraphBoundedLabels (g d : ℕ) (b bStar : O) : Set (Polynomial ℚ) :=
  {p | p.natDegree ≤ g ∧ ∀ i : Fin (g + 1),
    ∃ r : Fin (cubicGraphRankBound g d b bStar (i.val + 1) + 1),
      p.eval ((i.val + 1 : ℕ) : ℚ) = (r.val : ℚ)}

/-- The finitely many possible evaluation tuples determine the polynomials. -/
theorem cubicGraphBoundedLabels_finite (g d : ℕ) (b bStar : O) :
    (cubicGraphBoundedLabels g d b bStar).Finite := by
  classical
  let S := cubicGraphBoundedLabels g d b bStar
  let ev (p : S) (i : Fin (g + 1)) := Classical.choose (p.property.2 i)
  let : Finite S := Finite.of_injective ev (by
    intro p q hpq
    apply Subtype.ext
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq p.val q.val
      (f := fun i : Fin (g + 1) => ((i.val + 1 : ℕ) : ℚ))
    · intro i j hij
      apply Fin.ext
      have h : i.val + 1 = j.val + 1 := Nat.cast_injective (R := ℚ) hij
      exact Nat.add_right_cancel h
    · intro i
      rw [Classical.choose_spec (p.property.2 i), Classical.choose_spec (q.property.2 i)]
      exact congrArg (fun r : Fin _ => (r.val : ℚ)) (congrFun hpq i)
    · simpa only [Fintype.card_fin, max_lt_iff, Nat.lt_succ_iff]
        using And.intro p.property.1 q.property.1)
  exact Set.toFinite S

section Field

variable {P : Prerequisites.{u}} {g d n : ℕ}
    {R K : Type u} [CommRing R] [Field K] [IsAlgClosed K]
    (a : Datum P (Spec (CommRingCat.of R)) g d n)
    {M : a.abelian.X.left.Modules} (eM : M ≅ a.cubicBundle.obj)
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    (α : O →+* CategoryTheory.End ((AbelianScheme.baseChange s).obj a.abelian)) (b bStar : O)

local notation "aₖ" => a.pullback s
local notation "χ" => (α b).asHom
local notation "pb" => Scheme.Modules.pullback

include eM in
/-- Each geometric graph of an actual order action satisfies the bounded polynomial
label for the chosen element and its Rosati adjoint. -/
theorem exists_cubicGraphBoundedLabel
    (G : ProjectiveEndomorphismGraphPieces a.abelian M)
    (hRosati : (α bStar).asHom ≫ (aₖ).polarization =
      (aₖ).polarization ≫ (aₖ).dualWitness.map P (aₖ).dualWitness χ) :
    ∃ q ∈ cubicGraphBoundedLabels g d b bStar,
      Set.range (G.comparisonAllTests.hom.app (op (Over.mk s)) χ).left ⊆ G.opens q := by
  let B := (aₖ).abelian
  let v := hom χ
  let N := LineBundle.graphBundle v (aₖ).cubicBundle
  let p := lineBundleEulerPolynomial B.X.hom N g
  let c : B.X.left ⟶ pullback a.abelian.X.hom s := 𝟙 _
  let χ' : RelativeHom a.abelian.toCommGroupScheme a.abelian.toCommGroupScheme (Over.mk s) := χ
  have hc : c ≫ pullback.snd a.abelian.X.hom s = B.X.hom := Category.id_comp _
  have hv : v ≫ c ≫ pullback.fst a.abelian.X.hom s = c ≫ fstMap χ' := by
    simp only [c, Category.id_comp]
    rfl
  let e : (pb (c ≫ pullback.fst a.abelian.X.hom s)).obj M ≅
      tensorPow (aₖ).cubicBundle.obj 1 :=
    (Scheme.Modules.pullbackCongr (Category.id_comp _)).app M ≪≫
      (pb (pullback.fst a.abelian.X.hom s)).mapIso eM ≪≫
      ((LineBundle.forget _).mapIso (a.cubicBundlePullbackIso s)).symm ≪≫
      (tensorPowOneIso (aₖ).cubicBundle.obj).symm
  let : IsIso c := inferInstanceAs (IsIso (𝟙 _))
  have hRank (k : ℕ) :
      ProjectiveEndomorphismGraphPieces.fibreGraphSectionRank
        (L := M) s χ K (RingHom.id K) k =
      Module.finrank K ((relativeGlobalSections B.X.hom).obj (tensorPow N.obj k)) := by
    have h := ProjectiveEndomorphismGraphPieces.fibreGraphSectionRank_eq_finrank
      χ' M c v B.X.hom hc hv (aₖ).cubicBundle 1 e k
    rw [one_mul] at h
    exact h
  let : IsLocallyNoetherian B.X.left := LocallyOfFiniteType.isLocallyNoetherian B.X.hom
  let : CompactSpace B.X.left := (quasiCompact_iff_compactSpace B.X.hom).mp inferInstance
  let : IsNoetherian B.X.left := ⟨⟩
  let : B.X.left.IsSeparated :=
    (HasAffineProperty.iff_of_isAffine (P := @IsSeparated) (f := B.X.hom)).mp inferInstance
  have hdim := Langlands.AlgebraicGeometry.fieldSmoothTopologicalKrullDim K B.X.left
    B.X.hom g (aₖ).dimension inferInstance
  have hEval (k : ℕ) (hk : 0 < k) :
      p.eval (k : ℚ) =
        (ProjectiveEndomorphismGraphPieces.fibreGraphSectionRank
          (L := M) s χ K (RingHom.id K) k : ℚ) := by
    let Nk : LineBundle B.X.left := ⟨tensorPow N.obj k, tensorPow_isLocallyFreeRankOne _ N k⟩
    let hf := lineBundleTensorPow_hasFiniteCohomology B.X.hom N k
    have hEuler := lineBundleEulerPolynomial_eval B.X.hom N g hdim k hf
    have hAmpleN : N.IsAmple := LineBundle.graphBundle_isAmple v (aₖ).cubicBundle_isAmple
    have hAmpleNk : Nk.IsAmple := positiveTensorPowerAmple _ N Nk k hk hAmpleN ⟨Iso.refl _⟩
    have h := congrArg (Int.cast : ℤ → ℚ) (eulerCharacteristic_eq_finrank_ample B Nk hAmpleNk hf)
    rw [hRank k]
    exact hEuler.trans (by simpa only [Int.cast_natCast] using h)
  refine ⟨p, ⟨lineBundleEulerPolynomial_natDegree_le B.X.hom N g, ?_⟩, ?_⟩
  · intro i
    let k := i.val + 1
    have hk : 0 < k := Nat.succ_pos _
    let r := ProjectiveEndomorphismGraphPieces.fibreGraphSectionRank (L := M) s χ K (RingHom.id K) k
    have hRankPow : r = Module.finrank K ((relativeGlobalSections B.X.hom).obj
        ((aₖ).cubicGraphPowerBundle χ k).obj) :=
      (hRank k).trans (((relativeGlobalSections B.X.hom).mapIso
        ((aₖ).cubicGraphPowerBundleIso χ k)).toLinearEquiv.finrank_eq).symm
    have hsq : r ^ 2 ≤ cubicGraphRankBound g d b bStar k := by
      rw [hRankPow]
      exact (aₖ).cubicGraphPowerBundle_finrank_sq_le α b bStar hRosati k hk
    have hr : r ≤ r ^ 2 := Nat.le_self_pow two_ne_zero _
    exact ⟨⟨r, Nat.lt_succ_of_le (hr.trans hsq)⟩, hEval k hk⟩
  · apply (G.range_subset_open_iff_self p s χ).mpr
    exact (eventually_ge_atTop (1 : ℕ)).mono fun k hk => (hEval k hk).symm

end Field

#print axioms cubicGraphBoundedLabels_finite
#print axioms exists_cubicGraphBoundedLabel

end Langlands.Shimura.PEL
