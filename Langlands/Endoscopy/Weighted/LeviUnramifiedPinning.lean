import Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
import Langlands.Endoscopy.Weighted.IntegralPinningModel
import Langlands.Endoscopy.Weighted.DiagramPlaceAction

/-! # The Frobenius test from integral pinning words on the covering Levi -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.CoveringLevi
open LocalGalois LocalGalois.Separable ValuativeRel
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Γ" => Gal(SeparableClosure F/F)
local notation "Ω" => SeparableClosure F

namespace MatchedPinning

variable {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] (E : MatchedPinning R)

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

/-- The reference torus splits over the unramified extension. Both sets of
    Springer representatives are described by words. The exponents express
    the embedded Lie coroots on the common set of inversion labels. -/
structure UnramifiedData where
  split : IsSplitTorus (baseChanged F (inertiaFixedField F) R.S.toGrp)
  period : ¬residueChar F ∣ R.T.n
  spectral : ∀ z : R.K, ‖z‖ = spectralNorm F R.K z
  roots : R.q = R.R.transferRoots R.m.regular spectral R.odd R.q.s R.m.ε
  weilMap : E.W →* Gal(SeparableClosure F/F)
  dense : DenseRange weilMap
  regular : ∀ f : Γ → E.U, IsLocallyConstant f → E.C.regular f
  b : R.R.CorootSystem dense regular E.Q R.q.s E.Z.representative
  word : b.PinnedWord R.q.a E.t
  springer : ∀ σ τ, b.inversions σ = b.inversions τ → E.t.n σ = E.t.n τ
  multiplicity : R.R.Place Ω → ℤ
  lieCoroot : ∀ σ, E.i.incl (E.p.r σ).val = E.t.sc
    (∏ k ∈ b.inversions σ, b.coroot k (b.positiveData R.q.b k) ^ multiplicity k)
  lieWord : Finset (R.R.Place Ω) → List E.S
  lieSpringer : ∀ σ, E.p.n σ = (lieWord (b.inversions σ)).prod
  model : IntegralPointModel F E.C.act₀
  A : IntegralPinningModel model E.t.sc
  g : E.t.g ∈ A.units
  lie_g : E.i.incl E.p.g ∈ A.units
  coroot : ∀ k : R.R.Place Ω, ∀ z : (R.R.rootField k.1)ˣ, ‖(z : R.R.rootField k.1)‖ = 1 →
    E.t.sc (b.coroot k (Units.map k.2.toMonoidHom z)) ∈ A.units
  φ : Γ
  lift : SepClosed.absoluteResidueHom F (SeparableClosure F) φ =
    Galois.FiniteField.arithmeticFrobenius 𝓀[F]
  ambientLetter : ∀ x ∈ (word.expression φ).word, x.ambient ∈ A.units
  lieLetter : ∀ x ∈ lieWord (b.inversions φ), E.i.incl x ∈ A.units
  [dualTop : TopologicalSpace E.U']
  Λ : Type
  [comm : CommGroup Λ]
  P : PointReciprocity E.Q Λ
  first : ∀ w ∈ P.inertia, E.Z.p w = E.Z.p 1
  second : ∀ w ∈ P.inertia, E.Z.q w = E.Z.q 1
  adjUnits : Subgroup E.J'
  preserves : ∀ x ∈ A.units, E.π x ∈ adjUnits
  twist : ∀ x ∈ adjUnits, E.B.ad E.t.e x ∈ adjUnits
  val : ∀ v, E.t.ad v ∈ adjUnits → P.val v = 1
  point : E.t.ad E.t.ν ∈ adjUnits

namespace UnramifiedData
variable {E} (d : E.UnramifiedData)
attribute [local instance] comm

include d in
theorem units : R.q.UnitData := by
  have h := R.R.unitData_of_unramified R.m.regular d.spectral R.odd R.q.s R.m.ε
    d.period d.split R.m.split
  rwa [← d.roots] at h

omit [Normal F R.K] in
theorem two_mem (k : R.R.Place Ω) :
    E.t.sc (d.b.coroot k (Units.mk0 2 two_ne_zero)) ∈ d.A.units := by
  have h2 : ‖(2 : R.K)‖ = 1 := by
    simpa using norm_natCast_eq_one_of_not_dvd (DiagramRootChart.spectral_residue_lt d.spectral)
      (Nat.not_dvd_of_pos_of_lt (by decide) R.odd)
  have h := d.coroot k (Units.mk0 2 two_ne_zero)
    ((congrArg norm (map_ofNat (R.R.rootField k.1).val 2)).trans h2)
  have he : Units.map k.2.toMonoidHom (Units.mk0 2 two_ne_zero) = Units.mk0 2 two_ne_zero :=
    Units.ext (map_ofNat k.2 2)
  rwa [he] at h

omit [Normal F R.K] in
theorem positive_mem (a : ∀ i, (R.R.rootField i)ˣ)
    (ha : ∀ i, ‖(a i : R.R.rootField i)‖ = 1) (k : R.R.Place Ω) :
    E.t.sc (d.b.coroot k (d.b.positiveData a k)) ∈ d.A.units := by
  have h := d.coroot k _ (ha k.1)
  unfold DiagramRootChart.CorootSystem.positiveData
  split
  · exact h
  split
  · exact h
  have he : -Units.map k.2.toMonoidHom (a k.1) = Units.map k.2.toMonoidHom (-a k.1) :=
    Units.ext (map_neg k.2 _).symm
  rw [he]
  exact d.coroot k _ (by rw [Units.val_neg, norm_neg]; exact ha k.1)

theorem ambient_r (σ : Γ) : E.t.sc (E.t.r σ) ∈ d.A.units := by
  rw [d.word.coroot_eq]
  change d.b.mwProduct R.q.a σ ∈ d.A.units.comap E.t.sc
  unfold DiagramRootChart.CorootSystem.mwProduct DiagramRootChart.CorootSystem.product
  refine Subgroup.mul_mem _ (Subgroup.prod_mem _ fun k _ => d.positive_mem R.q.a d.units.group k)
    (Subgroup.prod_mem _ fun k _ => ?_)
  rw [map_div]
  exact Subgroup.div_mem (d.A.units.comap E.t.sc) (d.positive_mem R.q.a d.units.group k) (d.two_mem k)

theorem lie_r (σ : Γ) : E.i.incl (E.p.r σ).val ∈ d.A.units := by
  rw [d.lieCoroot]
  change _ ∈ d.A.units.comap E.t.sc
  exact Subgroup.prod_mem _ fun k _ => Subgroup.zpow_mem _
    (show d.b.coroot k (d.b.positiveData R.q.b k) ∈ d.A.units.comap E.t.sc from
      d.positive_mem R.q.b d.units.lie k) _

omit [Normal F R.K] in
theorem ambient_n : E.t.n d.φ ∈ d.A.units := by
  rw [← d.word.ambient_eq]
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
  exact d.ambientLetter u hu

omit [Normal F R.K] in
theorem lie_n : E.i.incl (E.p.n d.φ) ∈ d.A.units := by
  rw [d.lieSpringer]
  exact (d.A.units.comap E.i.incl).list_prod_mem d.lieLetter

def g₀ (E : MatchedPinning R) : E.J := E.t.g * (E.i.incl E.p.g)⁻¹

omit [Normal F R.K] [Algebra R.K (SeparableClosure F)] [IsScalarTower F R.K (SeparableClosure F)] in
theorem pin : E.t.g = g₀ E * E.i.incl E.p.g := by simp [g₀]

omit [Normal F R.K] in
theorem g₀_mem : g₀ E ∈ d.A.units := d.A.units.mul_mem d.g (d.A.units.inv_mem d.lie_g)

theorem integral : d.model.model.HasIntegralCoordinates Ω
    (E.p.integralCoordinate E.t E.χ E.i d.model d.φ) := by
  apply d.A.integral
  rw [E.p.relative_coord E.t E.χ E.i (g₀ E) pin]
  unfold LieSplitting.difference
  rw [map_mul E.i.incl]
  exact d.A.units.mul_mem (d.A.units.mul_mem (d.A.units.mul_mem
    (d.A.units.mul_mem (d.A.units.mul_mem (d.ambient_r _) d.ambient_n) (d.A.units.inv_mem d.lie_g))
    (d.A.units.mul_mem (d.A.units.inv_mem d.g₀_mem) (d.A.smul_mem _ d.g₀_mem))) d.lie_g)
    (d.A.units.inv_mem (d.A.units.mul_mem (d.lie_r _) d.lie_n))

include d in
theorem prod (σ : Γ) (hσ : σ ∈ separableInertia F) :
    E.t.sc (E.t.r σ) * E.t.n σ = E.i.incl ((E.p.r σ).val * E.p.n σ) := by
  have ht := d.word.inertia d.split R.m.split d.springer σ hσ
  have hi := (d.b.inversions_inertia d.split R.m.split σ hσ).trans d.b.inversions_one.symm
  have hp : E.i.incl ((E.p.r σ).val * E.p.n σ) = E.i.incl ((E.p.r 1).val * E.p.n 1) := by
    rw [map_mul, map_mul, d.lieCoroot, d.lieCoroot, d.lieSpringer, d.lieSpringer, hi]
  have he := E.p.splitting 1 1
  simp only [one_smul, inv_mul_cancel, inv_one, mul_one] at he
  have h : (E.p.r 1).val * E.p.n 1 = 1 := mul_left_cancel (he.symm.trans (mul_one _).symm)
  rw [ht, hp, h, map_one]

def test : E.FrobeniusTest where
  dualTop := d.dualTop
  g₀ := g₀ E
  pin := pin
  period := d.period
  units := d.units.character
  unit_a := d.units.group
  unit_b := d.units.lie
  Λ := d.Λ
  comm := d.comm
  P := d.P
  unramified := by
    let := d.dualTop
    intro w hw
    apply E.Z.sc_injective
    rw [map_one, E.Z.coord, d.first w hw, d.second w hw, ← E.Z.coord]
    have he := E.Z.cocycle 1 1
    simp only [one_mul, map_one, MulAut.one_apply] at he
    rw [show E.Z.t 1 = 1 from mul_left_cancel (he.symm.trans (mul_one _).symm), map_one]
  model := d.model
  φ := d.φ
  lift := d.lift
  val a := by
    have h := d.preserves _ ((d.A.mem_iff _).mpr ⟨a, rfl⟩)
    apply d.val
    rw [E.t.differential]
    exact d.adjUnits.mul_mem (d.adjUnits.inv_mem (d.twist _ h)) h
  lc := d.word.lc d.springer (d.A.lc d.g)
  integral := d.integral
  fixed := d.A.inertia d.g₀_mem
  prod := d.prod
  point := d.val _ d.point

include d in
theorem relative_one : E.relative = 1 := E.relative_one d.test

end UnramifiedData
end MatchedPinning
end Langlands.Endoscopy.Weighted.CoveringLevi
