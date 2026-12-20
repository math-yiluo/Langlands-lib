import Langlands.Endoscopy.Weighted.IntegralFixedCosetProof
import Langlands.Endoscopy.Weighted.FixedResidueNeutral
import Langlands.GroupScheme.TwistedFixedLift
import Langlands.GroupScheme.IntegralModel.GenericPointGroup
import Langlands.GroupScheme.IntegralModel.BaseChangePoints

/-! # Fixed cosets over an extension with an integral defect from a smaller Henselian ring -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison AlgebraicGeometry.PointTopology

section Order

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- An extension to a model of an automorphism of order dividing `m` has order dividing `m`
on the points of the model. -/
theorem iterate_modelHom_eq_self {G : GroupScheme (Spec (CommRingCat.of K))}
    (M : IntegralModel R K G) (α : Aut G) (m : ℕ) (hαm : α ^ m = 1) (f : M.Hom M α.asIso.hom)
    (hf : IsIso f.hom) (A : CommAlgCat.{u} (CommRingCat.of R)) (p : M.group.affinePoints A) :
    (M.group.affinePointsTarget f.hom A)^[m] p = p := by
  let B := GroupScheme.baseChange (Spec.algebraMap R K)
  let Φ : Aut M.group →* Aut G :=
    (Aut.autMulEquivOfIso M.genericIso).toMonoidHom.comp (B.mapAut M.group)
  have hΦ (a : Aut M.group) :
      (Φ a).asIso.hom = M.genericIso.inv ≫ B.map a.asIso.hom ≫ M.genericIso.hom := rfl
  have hΦinj : Function.Injective Φ := by
    intro a a' h
    have h1 : B.map a.asIso.hom = B.map a'.asIso.hom := by
      have h2 := congrArg (fun x : Aut G => M.genericIso.hom ≫ x.asIso.hom ≫ M.genericIso.inv) h
      simpa only [hΦ, Iso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id,
        Category.comp_id] using h2
    exact Aut.ext (Iso.ext (IntegralModel.hom_eq_of_generic (M := M) (N := M) h1))
  let a : Aut M.group := Aut.of (asIso f.hom)
  have hΦa : Φ a = α := by
    refine Aut.ext (Iso.ext ?_)
    rw [hΦ]
    change M.genericIso.inv ≫ B.map f.hom ≫ M.genericIso.hom = α.asIso.hom
    rw [f.generic_comm, Iso.inv_hom_id_assoc]
  have ham : a ^ m = 1 := hΦinj (by rw [map_pow, hΦa, hαm, map_one])
  have hiter (n : ℕ) (q : M.group.affinePoints A) :
      (M.group.affinePointsTarget f.hom A)^[n] q = q ≫ (a ^ n).asIso.hom.hom.hom := by
    induction n generalizing q with
    | zero =>
      rw [Function.iterate_zero_apply, pow_zero]
      exact (Category.comp_id q).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, affinePointsTarget_apply, pow_succ, Aut.mul_asIso,
        Iso.trans_hom, Grp.comp_hom_hom, Category.assoc]
      rfl
  rw [hiter, ham]
  exact Category.comp_id p

end Order

/-- The fixed-coset assertion over strictly Henselian discrete valuation rings, assembled from
its proved ingredients. -/
theorem henselianFixedCoset : HenselianFixedCosetStatement.{u} :=
  henselianFixedCosetReduction GroupScheme.Dynamic.integralLimit
    (henselianFixedCosetRegularCocharacterReduction fixedTorusCentralizer)
    henselianFixedCosetTorus henselianFixedCosetUnipotent

section Local

variable {R₀ K₀ : Type u} [CommRing R₀] [IsDomain R₀] [IsNoetherianRing R₀] [Field K₀]
  [CharZero K₀] [Algebra R₀ K₀] [IsFractionRing R₀ K₀]

set_option maxHeartbeats 800000 in
/-- **Transporters over an extension with a defect from a Henselian ring.** Let `M` be a
reductive model over a Noetherian domain `R₀` of a connected reductive group `G` over its
fraction field `K₀` of characteristic zero, `α` an automorphism of `G` of order dividing a unit
`m` of `R₀` which extends to `M`, `i : D ⟶ G` its neutral fixed group and `N` a reductive model
of `D` mapping to `M` as a closed subgroup over `i`. Let `R` be a Noetherian Henselian local
`R₀`-algebra and `R'` a strictly Henselian discrete valuation ring over `R` into which `R`
injects with the same residue field, with fraction field `K'` over `K₀`. If `x ∈ G(K')` has
`x⁻¹ α(x)` in the image of `M(R)`, then `x = j(d) k` with `d ∈ D(K')` and `k` in the image of
`M(R)`. -/
theorem exists_eq_mul_of_defect (G : GroupScheme (Spec (CommRingCat.of K₀)))
    (hG : IsConnectedReductive G) (M : IntegralModel R₀ K₀ G) (hM : IsReductive M.group)
    (α : Aut G) (m : ℕ) (hm : 0 < m) (hmR : IsUnit (m : R₀)) (hαm : α ^ m = 1)
    (f : M.Hom M α.asIso.hom) (hf : IsIso f.hom)
    (D : GroupScheme (Spec (CommRingCat.of K₀))) (i : D ⟶ G) (hi : IsConnectedFixed α i)
    (N : IntegralModel R₀ K₀ D) (e : N.Hom M i) (hN : IsReductive N.group)
    (hcl : IsClosedSubgroup e.hom)
    (R : Type u) [CommRing R] [Algebra R₀ R] [HenselianLocalRing R] [IsNoetherianRing R]
    (R' K' : Type u) [CommRing R'] [IsDomain R'] [ValuationRing R'] [HenselianLocalRing R']
    [IsSepClosed (IsLocalRing.ResidueField R')] [IsNoetherianRing R'] [Field K']
    [Algebra R' K'] [IsFractionRing R' K'] [Algebra R₀ R'] [Algebra R R']
    [IsScalarTower R₀ R R'] [Algebra K₀ K'] [Algebra R₀ K'] [IsScalarTower R₀ R' K']
    [IsScalarTower R₀ K₀ K']
    (hRR' : Function.Injective (algebraMap R R'))
    (hres : Function.Surjective (algebraMap R (IsLocalRing.ResidueField R')))
    (x : G.affinePoints (CommAlgCat.of K₀ K')) (c : Lie.AffinePoints M.group R)
    (hx : M.genericPointMulEquiv K'
        (x⁻¹ * G.affinePointsTarget α.asIso.hom (CommAlgCat.of K₀ K') x) =
      Lie.affineMap M.group
        ((IsScalarTower.toAlgHom R₀ R' K').comp (IsScalarTower.toAlgHom R₀ R R')) c) :
    ∃ (d : D.affinePoints (CommAlgCat.of K₀ K')) (k : Lie.AffinePoints M.group R),
      x = D.affinePointsTarget i (CommAlgCat.of K₀ K') d *
        (M.genericPointMulEquiv K').symm (Lie.affineMap M.group
          ((IsScalarTower.toAlgHom R₀ R' K').comp (IsScalarTower.toAlgHom R₀ R R')) k) := by
  classical
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth M.group.X.hom := hM.smooth
  have : NeZero m := ⟨hm.ne'⟩
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K₀ K').injective
  let gR : R →ₐ[R₀] K' := (IsScalarTower.toAlgHom R₀ R' K').comp (IsScalarTower.toAlgHom R₀ R R')
  let g' : R' →ₐ[R₀] K' := IsScalarTower.toAlgHom R₀ R' K'
  let incl : R →ₐ[R₀] R' := IsScalarTower.toAlgHom R₀ R R'
  let φ := M.genericPointMulEquiv K'
  let τ := G.affinePointsTarget α.asIso.hom (CommAlgCat.of K₀ K')
  let j := D.affinePointsTarget i (CommAlgCat.of K₀ K')
  -- Extension of all data to `R'` and `K'`.
  let B := GroupScheme.baseChange (Spec.algebraMap K₀ K')
  let M' := M.baseChange R' K'
  let N' := N.baseChange R' K'
  let α' := B.mapAut G α
  have hGK : IsConnectedReductive (B.obj G) := hG.baseChange_fieldPoint _
  have hM' : IsReductive M'.group := hM.baseChange _
  have hN' : IsReductive N'.group := hN.baseChange _
  have hmR' : IsUnit (m : R') := by
    have h := hmR.map (algebraMap R₀ R')
    rwa [map_natCast] at h
  have hmRR : IsUnit (m : R) := by
    have h := hmR.map (algebraMap R₀ R)
    rwa [map_natCast] at h
  have hα'm : α' ^ m = 1 := by rw [← map_pow, hαm, map_one]
  have hf' : ∃ g : M'.Hom M' α'.asIso.hom, IsIso g.hom :=
    ⟨f.baseChangeCoefficients R' K',
      Functor.map_isIso (GroupScheme.baseChange (Spec.algebraMap R₀ R')) f.hom⟩
  have hi' : IsConnectedFixed α' (B.map i) := hi.baseChange _
  have hcl' : IsClosedSubgroup (e.baseChangeCoefficients R' K').hom :=
    IntegralModel.Hom.isClosedImmersion_baseChangeCoefficients e R' K' hcl
  -- The point over `K'` and its defect.
  let x' := (baseChangeCoeffEquiv K₀ K' G).symm x
  have hτ' (y : rationalPoints (baseChanged K₀ K' G)) :
      baseChangeCoeffEquiv K₀ K' G (rationalPoints.map α'.asIso.hom y) =
        τ (baseChangeCoeffEquiv K₀ K' G y) :=
    baseChangeCoeffEquiv_map K₀ K' α.asIso.hom y
  have hx' : x'⁻¹ * rationalPoints.map α'.asIso.hom x' ∈ M'.integralPoints := by
    have hmem : x⁻¹ * τ x ∈ M'.coefficientIntegralPoints K₀ K' := by
      rw [IntegralModel.mem_baseChange_coefficientIntegralPoints_iff]
      refine ⟨Lie.affineMap M.group incl c, ?_⟩
      rw [← M.genericPointMulEquiv_apply]
      change Lie.affineMap M.group g' (Lie.affineMap M.group incl c) = φ (x⁻¹ * τ x)
      rw [← Lie.affineMap_comp]
      exact hx.symm
    rw [IntegralModel.mem_coefficientIntegralPoints_iff] at hmem
    convert hmem using 1
    apply (baseChangeCoeffEquiv K₀ K' G).injective
    rw [MulEquiv.apply_symm_apply, map_mul, map_inv, hτ', MulEquiv.apply_symm_apply]
  -- The fixed-coset assertion over `R'`.
  obtain ⟨d', k', hk', hxk⟩ := henselianFixedCoset R' K' (B.obj G) hGK M' hM' α' m hm hmR'
    hα'm hf' (B.obj D) (B.map i) hi' N' (e.baseChangeCoefficients R' K') hN' hcl' x' hx'
  let d₁ := baseChangeCoeffEquiv K₀ K' D d'
  let kk := baseChangeCoeffEquiv K₀ K' G k'
  have hxdk : x = j d₁ * kk := by
    have h := congrArg (baseChangeCoeffEquiv K₀ K' G) hxk
    rw [MulEquiv.apply_symm_apply, map_mul, baseChangeCoeffEquiv_map] at h
    exact h
  have hkk : kk ∈ M'.coefficientIntegralPoints K₀ K' := by
    rw [IntegralModel.mem_coefficientIntegralPoints_iff, MulEquiv.symm_apply_apply]
    exact hk'
  rw [IntegralModel.mem_baseChange_coefficientIntegralPoints_iff] at hkk
  obtain ⟨κ₁', hκ₁⟩ := hkk
  let κ₁ : Lie.AffinePoints M.group R' := κ₁'
  have hφkk : φ kk = Lie.affineMap M.group g' κ₁ := by
    rw [M.genericPointMulEquiv_apply]
    exact hκ₁.symm
  -- The twisted equation for `κ₁`.
  have hjd : τ (j d₁) = j d₁ := by
    change (d₁ ≫ i.hom.hom) ≫ α.asIso.hom.hom.hom = d₁ ≫ i.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hi.comp_eq]
  have hτkk : τ kk = kk * (x⁻¹ * τ x) := by
    rw [hxdk, map_mul, hjd]
    group
  have hk : κ₁ ≫ f.hom.hom.hom = κ₁ * Lie.affineMap M.group incl c := by
    have hg'inj : Function.Injective g' := IsFractionRing.injective R' K'
    apply TwistedFixed.affineMap_injective g' hg'inj
    rw [TwistedFixed.affineMap_comp_hom, map_mul, ← hφkk, ← Lie.affineMap_comp]
    change φ kk ≫ f.hom.hom.hom = φ kk * Lie.affineMap M.group gR c
    rw [← hx, ← map_mul, ← hτkk, M.genericPointMulEquiv_naturality K' f]
  -- Henselian lifting of the twisted fixed point.
  let κ := IsLocalRing.ResidueField R'
  have : IsScalarTower R₀ R κ := IsScalarTower.of_algebraMap_eq fun r => by
    change IsLocalRing.residue R' (algebraMap R₀ R' r) =
      IsLocalRing.residue R' (algebraMap R R' (algebraMap R₀ R r))
    rw [← IsScalarTower.algebraMap_apply]
  let ψ : R' →ₐ[R] κ := IsScalarTower.toAlgHom R R' κ
  have hinclR : (Algebra.ofId R R').restrictScalars R₀ = incl := AlgHom.ext fun _ => rfl
  obtain ⟨k₀, hk₀, hk₀res⟩ := TwistedFixed.exists_twisted_fixed_lift (H := M.group) f.hom
    (m := m) (iterate_modelHom_eq_self M α m hαm f hf) hmRR c hRR' hres ψ κ₁
    (by rw [TwistedFixed.liftPt, hinclR]; exact hk)
  -- The quotient of the two integral factors is fixed and has trivial reduction.
  let k₀' : Lie.AffinePoints M.group R' := Lie.affineMap M.group incl k₀
  let y := κ₁ * k₀'⁻¹
  have hk₀' : k₀' ≫ f.hom.hom.hom = k₀' * Lie.affineMap M.group incl c := by
    change Lie.affineMap M.group incl k₀ ≫ f.hom.hom.hom = _
    rw [← TwistedFixed.affineMap_comp_hom, hk₀, map_mul]
  have hy : y ≫ f.hom.hom.hom = y := by
    change (κ₁ * k₀'⁻¹) ≫ f.hom.hom.hom = κ₁ * k₀'⁻¹
    rw [Lie.mul_comp_hom, TwistedFixed.inv_comp_hom, hk, hk₀']
    group
  have hρ : (IsScalarTower.toAlgHom R₀ R' κ) = ψ.restrictScalars R₀ := AlgHom.ext fun _ => rfl
  have hy1 : Lie.affineMap M.group (IsScalarTower.toAlgHom R₀ R' κ) y = 1 := by
    have hlift : Lie.affineMap M.group incl k₀ = TwistedFixed.liftPt k₀ R' := by
      rw [TwistedFixed.liftPt, hinclR]
    have hk₀K : Lie.affineMap M.group (ψ.restrictScalars R₀) k₀' = TwistedFixed.liftPt k₀ κ := by
      change Lie.affineMap M.group (ψ.restrictScalars R₀) (Lie.affineMap M.group incl k₀) = _
      rw [hlift, TwistedFixed.affineMap_liftPt]
    change Lie.affineMap M.group (IsScalarTower.toAlgHom R₀ R' κ) (κ₁ * k₀'⁻¹) = 1
    rw [map_mul, map_inv, hρ, hk₀K, hk₀res, mul_inv_cancel]
  -- `y` is a point of the neutral fixed group.
  obtain ⟨d₂, hd₂⟩ := exists_neutral_of_residue_eq_one M α m hm hmR hαm f hf i hi y hy hy1 g'
  refine ⟨d₁ * d₂, k₀, ?_⟩
  have hκ₁ : κ₁ = y * k₀' := by
    change κ₁ = κ₁ * k₀'⁻¹ * k₀'
    group
  have hφj : φ (j d₂) = Lie.affineMap M.group g' y := by
    rw [M.genericPointMulEquiv_apply]
    exact hd₂
  have hgR : Lie.affineMap M.group g' k₀' = Lie.affineMap M.group gR k₀ := by
    change Lie.affineMap M.group g' (Lie.affineMap M.group incl k₀) = _
    rw [← Lie.affineMap_comp]
  rw [hxdk, map_mul, mul_assoc]
  congr 1
  apply φ.injective
  rw [map_mul, hφkk, hφj, MulEquiv.apply_symm_apply, hκ₁, map_mul, hgR]

end Local

end Langlands.Endoscopy.Weighted
