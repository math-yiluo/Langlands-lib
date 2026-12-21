import Langlands.Endoscopy.Weighted.OrbitSequences
import Langlands.Endoscopy.Weighted.ResidualLift

/-! # Pullback at the semisimple point of a diagram -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

namespace TorusSequence
variable {Γ I : Type*} [Group Γ] {A P T : I → Type*}
  [∀ i, CommGroup (A i)] [∀ i, CommGroup (P i)] [∀ i, CommGroup (T i)]
  [∀ i, MulDistribMulAction Γ (A i)] [∀ i, MulDistribMulAction Γ (P i)]
  [∀ i, MulDistribMulAction Γ (T i)] (S : ∀ i, TorusSequence Γ (A i) (P i) (T i))

theorem pi_defect (σ : Γ) (t : ∀ i, T i) (i : I) :
    (pi S).defect σ t i = (S i).defect σ (t i) := by
  apply (S i).inj
  rw [(S i).inc_defect]
  exact congrFun ((pi S).inc_defect σ t) i

theorem pi_coordinate {x : ∀ i, P i} {t : ∀ i, T i} (h : (pi S).proj x = t) (i : I) :
    (pi S).coordinate h i = (S i).coordinate (x := x i) (t := t i) (congrFun h i) := by
  apply (S i).inj
  apply mul_right_cancel (b := (S i).lift (t i))
  exact (congrFun ((pi S).coordinate_eq h) i).trans
    ((S i).coordinate_eq (x := x i) (t := t i) (congrFun h i)).symm

end TorusSequence

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots

variable (q : DiagramTransferRoots R)

theorem symm_of_support (i : q.support) : R.Symmetric i.val := ((q.mem_support i).mp i.property).1

abbrev reversal (i : q.support) := (q.symm_of_support i).reverses.involution

abbrev Induced (Ω : Type) [Field Ω] [Algebra F Ω] := ∀ i : q.support, RootOrbitUnits F (R.rootField i.val) Ω
abbrev Signed (Ω : Type) [Field Ω] [Algebra F Ω] := ∀ i : q.support, normOne (q.reversal i) Ω
abbrev Unordered (Ω : Type) [Field Ω] [Algebra F Ω] := ∀ i : q.support, pairs (q.reversal i) Ω

variable {q} {Ω : Type} [Field Ω] [Algebra F Ω] (g : ∀ i : q.support, Gauge (q.reversal i) Ω)

def norms : TorusSequence Gal(Ω/F) (q.Signed Ω) (q.Induced Ω) (q.Unordered Ω) :=
  TorusSequence.pi fun i : q.support => normSequence (q.reversal i) (q.symm_of_support i).involutive (g i)

def quotients : TorusSequence Gal(Ω/F) (q.Unordered Ω) (q.Induced Ω) (q.Signed Ω) :=
  TorusSequence.pi fun i : q.support => quotientSequence (q.reversal i) (q.symm_of_support i).involutive (g i)

variable [CharZero K] (q) (ε : rationalPoints S.toGrp)

def diagonalLift (Ω : Type) [Field Ω] [Algebra F Ω] : q.Induced Ω :=
  fun i => diagonal F Ω (q.lift ε i.val)

theorem fixed_diagonalLift (σ : Gal(Ω/F)) : σ • q.diagonalLift ε Ω = q.diagonalLift ε Ω :=
  funext fun i => smul_diagonal (q.lift ε i.val) σ

/-- Signed group and Lie denominators at the symmetric roots in the support. -/
structure Signs : Prop where
  group : ∀ i : q.support, (q.symm_of_support i).signAut (q.a i) = -(q.a i : R.rootField i)
  lie : ∀ i : q.support, (q.symm_of_support i).signAut (q.denominator ε i) =
    -(q.denominator ε i : R.rootField i)

variable {q ε} {t : q.Signed Ω}

/-- Root values of the semisimple point in every embedding. -/
def HasValues (q : DiagramTransferRoots R) (ε : rationalPoints S.toGrp) (t : q.Signed Ω) : Prop :=
  ∀ (i : q.support) (j : R.rootField i.val →ₐ[F] Ω), (coord (t i).val j : Ω) = j (R.value ε i.val)

theorem defect_at (h : (quotients g).proj (q.diagonalLift ε Ω) = t) (σ : Gal(Ω/F))
    (i : q.support) (j : R.rootField i.val →ₐ[F] Ω) (hj : j ∈ (g i).pos) :
    coord ((norms g).defect σ ((quotients g).coordinate h) i).val j =
      if σ.symm.toAlgHom.comp j ∈ (g i).pos then 1 else
        (coord (diagonal F Ω (q.lift ε i.val)) j)⁻¹ := by
  unfold quotients at h
  unfold norms quotients
  erw [TorusSequence.pi_defect, TorusSequence.pi_coordinate _ h i]
  exact lifted_defect (q.reversal i) (q.symm_of_support i).involutive (g i) σ
    (x := diagonal F Ω (q.lift ε i.val)) (t := t i) (congrFun h i)
    (smul_diagonal (q.lift ε i.val) σ) j hj

variable {U₀ V₀ : Type*} [CommGroup U₀] [CommGroup V₀] {X₀ : TorusComplex Gal(Ω/F) U₀ V₀}
  {y : (Gal(Ω/F) → U₀) × V₀} (c : (norms g).Coordinates (quotients g) X₀)

theorem fixed_coordinate (h : (quotients g).proj (q.diagonalLift ε Ω) = c.root y.2)
    (hy : X₀.IsCycle y) (σ : Gal(Ω/F)) :
    c.enlarge.act σ ((quotients g).coordinate h) * c.enlarge.right σ y.2 =
      (quotients g).coordinate h := by
  apply c.fixed h (q.fixed_diagonalLift ε) _ σ
  intro τ
  have he := c.kills (y.1 τ)
  rw [hy.2.2, map_mul, map_inv, inv_mul_eq_one] at he
  exact he.symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω]
  [Algebra K Ω] [IsScalarTower F K Ω]
  {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z) (hz : Y.IsCycle z)

private local instance rootGalois (i : R.Index) : IsGalois (R.rootField i) Ω :=
  IsGalois.tower_top_of_isGalois F (R.rootField i) Ω

include b hz in
theorem Signs.proj (hs : q.Signs ε) (ht : q.HasValues ε t) :
    (quotients g).proj (q.diagonalLift ε Ω) = t := by
  funext i
  apply Subtype.ext
  apply RootOrbitUnits.ext
  intro j
  rw [ht, ← q.lift_quotient ε b hz i i.property (q.symm_of_support i) (hs.group i) (hs.lie i),
    map_div₀]
  change (coord (diagonal F Ω (q.lift ε i.val) / opposite (q.reversal i)
    (diagonal F Ω (q.lift ε i.val))) j : Ω) = _
  rw [map_div, Pi.div_apply, Units.val_div_eq_div_val]
  rfl

end DiagramTransferRoots

namespace DiagramRootChart.NormCharacters
variable [CharZero K] (N : NormCharacters R) (e : ∀ i, N.Extension i)
  (s : D.Y →+ Additive ℂˣ) (ε : rationalPoints S.toGrp) (d : ∀ i, (R.rootField i)ˣ)

theorem signs_adapted (hs : ∀ i (h : R.Symmetric i), h.signAut (d i) = -(d i : R.rootField i)) :
    (N.adapted e s ε d).Signs ε where
  group i := RestrictedRootCase.adjusted_sign ((R.orbit i.val).kind s) _ _
    (hs i.val ((N.adapted e s ε d).symm_of_support i))
  lie i := by
    rw [denominator_adapted]
    exact hs _ _

end DiagramRootChart.NormCharacters
end Langlands.Endoscopy.Weighted
