import Langlands.Endoscopy.Weighted.DiagramChange
import Langlands.Endoscopy.Weighted.DiagramRelative

/-! # Moving the type 3 correction into the pinned pairing -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal TwistedConjugacy LocalDuality StableOrbit

section
variable {Γ U V J J' Y' : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup U] [CommGroup V]
  [Group J] [Group J'] [MulDistribMulAction Γ J] [MulAction Γ Y']
  {X : TorusComplex Γ U V} {B₀ : TwistedSpace J' Y'} {π : J →* J'}
  (t : PinnedTorus X B₀ π) (reg : ∀ f : Γ → U, IsLocallyConstant f → X.regular f)
  (hl : IsLocallyConstant t.v) (x : splittingChanges X)

namespace PinnedTorus

private theorem shifted_coord (σ : Γ) :
    t.sc (x.val σ * t.v σ) = t.sc (x.val σ * t.r σ) * t.n σ * (t.g⁻¹ * σ • t.g) := by
  simp only [map_mul, t.coord, mul_assoc]

private theorem shifted_splitting (σ τ : Γ) :
    t.sc (x.val (σ * τ) * t.r (σ * τ)) * t.n (σ * τ) =
      t.sc (x.val σ * t.r σ) * t.n σ * (t.g⁻¹ * σ • t.g) *
        (σ • (t.sc (x.val τ * t.r τ) * t.n τ)) * (t.g⁻¹ * σ • t.g)⁻¹ := by
  have hc : x.val (σ * τ) * t.v (σ * τ) =
      x.val σ * t.v σ * X.act₀ σ (x.val τ * t.v τ) := by
    rw [x.property.2.1, t.cocycle, map_mul]
    ac_rfl
  have he := congrArg t.sc hc
  rw [t.shifted_coord x, map_mul t.sc (x.val σ * t.v σ), t.sc_equivariant,
    t.shifted_coord x, t.shifted_coord x, smul_mul', smul_mul' σ t.g⁻¹, smul_inv', mul_smul] at he
  apply mul_right_cancel (b := t.g⁻¹ * σ • τ • t.g)
  rw [he]
  group

/-- Multiply the coroot product by a locally constant kernel cocycle,
keeping the Springer representatives and the torus point. -/
def shift (reg : ∀ f : Γ → U, IsLocallyConstant f → X.regular f)
    (hl : IsLocallyConstant t.v) (x : splittingChanges X) : PinnedTorus X B₀ π where
  __ := t
  r := x.val * t.r
  v := x.val * t.v
  fixed σ := by
    have hd := t.differential (x.val σ)
    rw [x.property.2.2, map_one, eq_inv_mul_iff_mul_eq, mul_one] at hd
    rw [Pi.mul_apply, map_mul t.sc, mul_assoc, map_mul π, map_mul (B₀.ad t.e), hd, t.fixed]
  splitting := t.shifted_splitting x
  coord := t.shifted_coord x
  regular := reg _ (x.property.1.mul hl)

theorem shift_representative :
    (t.shift reg hl x).representative = (x.val, 1) * t.representative :=
  Prod.ext rfl (one_mul _).symm

variable {A₀ : Type*} [CommGroup A₀] [MulDistribMulAction Γ A₀]
  (j : KernelTorusMap A₀ X) (u : Cocycle Γ A₀)

theorem shift_relative : (t.shift reg hl x).relative j u = (x.val, 1) * t.relative j u := by
  rw [relative, relative, shift_representative, mul_assoc]

end PinnedTorus
end

namespace DiagramRootChart.CorootSystem
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] {Ω : Type} [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [Algebra K Ω] [IsScalarTower F K Ω]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  {s : D.Y →+ Additive ℂˣ} [CharZero K]
  (N : R.NormCharacters) (e : ∀ i, N.Extension i) (a c : ∀ i, (R.rootField i)ˣ)

include N in
theorem inverse_pair (b : R.CorootSystem hp reg Q s z) (hz : Y.IsCycle z)
    (y y' : (Gal(Ω/F) → U) × V) (hy : X.IsCycle y) (hy' : X.IsCycle y')
    (he : y' = ((b.change R.typeThreeRatios).val, 1) * y) :
    ((Q.pair y' z)⁻¹ : ℂˣ) = (pairChange reg Q hz (b.change R.typeThreeRatios)) * (Q.pair y z)⁻¹ := by
  subst y'
  rw [Q.mul_left _ _ _ (splittingChanges.cycle reg _) hy hy' hz, mul_inv]
  have h := b.pair_sq R.typeThreeRatios hz N
  rw [pow_two] at h
  exact congrArg (· * (Q.pair y z)⁻¹) (inv_eq_of_mul_eq_one_right h)

variable {J J' Y' L M : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J] [MulAction Gal(Ω/F) Y']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]
  {B₀ : TwistedSpace J' Y'} {π : J →* J'} {ρ : L →* M}
  (t : PinnedTorus X B₀ π) (Z : WeilTorus Y ρ)
  (b : R.CorootSystem hp reg Q s Z.representative) (hl : IsLocallyConstant t.v)

/-- The pinned data after applying the type 3 inversion product. -/
def shifted (hl : IsLocallyConstant t.v) : PinnedTorus X B₀ π :=
  t.shift reg hl (b.change R.typeThreeRatios)

theorem absolute (ν : ∀ i, R.rootField i) (hr : ∀ i, ((N.roots e s a c).factor i).Regular (ν i))
    (lam₁ lamZ : ℂˣ) :
    (mwAbsolute Q t Z (N.roots e s a c).factor ν hr lam₁ lamZ : ℂ) =
      correctedDeltaII (N.roots e s a c).factor ν *
        ((lam₁⁻¹ * lamZ * (Q.pair (b.shifted t Z hl).representative Z.representative)⁻¹ : ℂˣ) : ℂ) := by
  have he := b.inverse_pair N Z.cycle _ _ t.cycle (b.shifted t Z hl).cycle
    (t.shift_representative reg hl _)
  rw [mwAbsolute_corrected, he, ← b.pair_typeThree Z.cycle N e a c]
  simp only [Units.val_mul]
  ac_rfl

variable {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀] [MulAction Gal(Ω/F) Y₀]
  [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀] {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀}
  [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀] (l : LieSplitting S₀ x₀ A₀)
  (ε : rationalPoints S.toGrp) (j : KernelTorusMap A₀ X)

theorem relative :
    (N.roots e s a c).relativeConstant Q t Z l ε j =
      ((N.roots e s a c).leading ε : ℂ) *
        ((Q.pair ((b.shifted t Z hl).relative j l.inverse) Z.representative)⁻¹ : ℂˣ) := by
  have hl' : IsLocallyConstant (b.shifted t Z hl).v :=
    (b.change R.typeThreeRatios).property.1.mul hl
  have he := b.inverse_pair N Z.cycle _ _
    (t.relative_cycle j l.inverse l.inverse_lc (reg _ (t.relative_lc j l.inverse l.inverse_lc hl)))
    ((b.shifted t Z hl).relative_cycle j l.inverse l.inverse_lc
      (reg _ ((b.shifted t Z hl).relative_lc j l.inverse l.inverse_lc hl')))
    (t.shift_relative reg hl _ j _)
  rw [DiagramTransferRoots.relativeConstant, he, Units.val_mul, b.pair_typeThree Z.cycle N e a c,
    mul_assoc]

end DiagramRootChart.CorootSystem
end Langlands.Endoscopy.Weighted
