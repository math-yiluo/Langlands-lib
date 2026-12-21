import Langlands.Endoscopy.Weighted.DiagramChi
import Langlands.Endoscopy.Weighted.RootOrbitSign

/-! # Changing the splitting data on the diagram root orbits -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramRootChart

/-- Ratios at root representatives, unchanged by sign reversal. -/
structure Ratios (R : DiagramRootChart C K S) where
  val : ∀ i, (R.rootField i)ˣ
  fixed : ∀ i (h : R.Symmetric i), h.signAut (val i) = val i

def Ratios.scalar (x : R.Ratios) (i : R.Index) (h : R.Symmetric i) : fixedUnits h.signAut :=
  ⟨x.val i, x.fixed i h⟩

/-- Restoring the original data after halving at the type 3 roots. -/
def typeThreeRatios [CharZero K] (R : DiagramRootChart C K S) : R.Ratios where
  val i := if (R.orbit i).Multipliable then Units.mk0 2 two_ne_zero else 1
  fixed i h := by split <;> simp [one_add_one_eq_two.symm]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] {Ω : Type} [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [Algebra K Ω] [IsScalarTower F K Ω]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  {s : D.Y →+ Additive ℂˣ}

/-- Coroot maps on the two kinds of orbits. The value of the projected
parameter on the chosen embedding is the norm of the dual root. -/
structure CorootSystem (R : DiagramRootChart C K S) (hp : DenseRange p)
    (reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f) (Q : TorusComplex.Pairing X Y)
    (s : D.Y →+ Additive ℂˣ) (z : (W → U') × V') where
  symmetric : ∀ i (h : R.Symmetric i),
    SymmetricPair (τ := h.reverses.involution) h.involutive hp reg Q
  asymmetric : ∀ i, ¬R.Symmetric i → AsymmetricCoroot F (R.rootField i) Ω X
  positive : ∀ i, ¬R.Symmetric i → Set (R.rootField i →ₐ[F] Ω)
  dual : ∀ i h, (symmetric i h).d.eval (base F (R.rootField i) Ω) z.2 = (R.orbit i).dualNorm s

namespace CorootSystem
variable (b : R.CorootSystem hp reg Q s z) (x : R.Ratios)

private local instance rootGalois (i : R.Index) : IsGalois (R.rootField i) Ω :=
  IsGalois.tower_top_of_isGalois F (R.rootField i) Ω

/-- Product on those members of one orbit pair that change sign. -/
def row (i : R.Index) : splittingChanges X :=
  if h : R.Symmetric i then (b.symmetric i h).change (x.scalar i h)
  else (b.asymmetric i h).change (b.positive i h) (x.val i)

/-- The splitting change on all restricted root orbits. -/
def change : splittingChanges X := ∏ i, b.row x i

variable (hz : Y.IsCycle z) (N : R.NormCharacters) (e : ∀ i, N.Extension i)

theorem pair_symmetric (i : R.Index) (h : R.Symmetric i) :
    pairChange reg Q hz (b.row x i) =
      if (R.orbit i).dualNorm s = 1 then 1 else N.character i h (x.scalar i h) := by
  rw [row, dite_eq_left h, ← b.dual i h]
  exact (b.symmetric i h).pair hz _ (N.character i h) (N.kernel i h) (x.scalar i h)

theorem pair_row (i : R.Index) :
    pairChange reg Q hz (b.row x i) = if (R.orbit i).dualNorm s = 1 then 1 else (e i).χ (x.val i) := by
  by_cases h : R.Symmetric i
  · rw [b.pair_symmetric x hz N i h, ← (e i).restrict h]
    rfl
  · rw [row, dite_eq_right h, AsymmetricCoroot.pair_change, (e i).asymmetric h]
    simp

theorem pair : pairChange reg Q hz (b.change x) =
    ∏ i, if (R.orbit i).dualNorm s = 1 then 1 else (e i).χ (x.val i) := by
  rw [change, map_prod]
  exact Finset.prod_congr rfl fun i _ => b.pair_row x hz N e i

include N in
theorem pair_sq : pairChange reg Q hz (b.change x) ^ 2 = 1 := by
  rw [change, map_prod, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases h : R.Symmetric i
  · rw [b.pair_symmetric x hz N i h]
    split
    · exact one_pow _
    · rw [← map_pow]
      exact (N.kernel i h _).mpr ⟨(x.scalar i h).val, relativeNorm_fixed h.signAut h.involutive _⟩
  · rw [row, dite_eq_right h, AsymmetricCoroot.pair_change, one_pow]

variable [CharZero K] (a c : ∀ i, (R.rootField i)ˣ)

theorem pair_two (i : R.Index) :
    (pairChange reg Q hz (b.row R.typeThreeRatios i) : ℂ) =
      ((N.roots e s a c).factor i).correction := by
  rw [b.pair_row _ hz N e]
  change ((if (R.orbit i).dualNorm s = 1 then 1 else (e i).χ (R.typeThreeRatios.val i) : ℂˣ) : ℂ) =
    if (R.orbit i).kind s = .doubled then atZero (e i).χ 2 else 1
  by_cases hm : (R.orbit i).Multipliable
  · by_cases he : (R.orbit i).dualNorm s = 1
    · simp [DiagramRootOrbit.kind, restrictedRootCase, he]
    by_cases h : R.Symmetric i
    · have hne : (b.symmetric i h).d.eval (base F (R.rootField i) Ω) z.2 ≠ 1 :=
        fun he' => he ((b.dual i h).symm.trans he')
      have hn := (b.dual i h).symm.trans ((b.symmetric i h).eval_neg hz _ hne)
      have hk : (R.orbit i).kind s = .doubled := by
        simp [DiagramRootOrbit.kind, restrictedRootCase, hm, hn]
      simp only [ite_eq_right he, ite_eq_left hk, typeThreeRatios, ite_eq_left hm]
      exact (atZero_apply (e i).χ (Units.mk0 (2 : R.rootField i) two_ne_zero)).symm
    · rw [ite_eq_right he]
      have ht : atZero (e i).χ 2 = 1 := N.asymmetric e s a c i h 2 two_ne_zero
      rw [ht, (e i).asymmetric h]
      simp
  · have hk : (R.orbit i).kind s ≠ .doubled := by
      unfold DiagramRootOrbit.kind restrictedRootCase
      split <;> simp [hm]
    rw [ite_eq_right hk]
    simp [typeThreeRatios, hm]

theorem pair_typeThree :
    (pairChange reg Q hz (b.change R.typeThreeRatios) : ℂ) =
      typeThreeCorrection (N.roots e s a c).factor := by
  change Units.coeHom ℂ (pairChange reg Q hz (b.change R.typeThreeRatios)) = _
  rw [change, map_prod, map_prod, typeThreeCorrection]
  exact Finset.prod_congr rfl fun i _ => b.pair_two hz N e a c i

end CorootSystem
end DiagramRootChart
end Langlands.Endoscopy.Weighted
