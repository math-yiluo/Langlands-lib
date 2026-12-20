import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.FixedTangent
import Langlands.Endoscopy.Weighted.LeviKillingPairingProof
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof
import Langlands.GroupScheme.Rational.LeviCocharacterLieWeights
import Langlands.GroupScheme.Unipotent.MultiplicativeTrivialityProof
import Langlands.GroupScheme.InnerAutomorphismHom
import Mathlib.Algebra.Lie.Killing

/-! # Moving determinants in twisted parabolic descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
universe u

namespace LeviDiscriminant

section Exact
open Weighted

variable {F P V Q : Type*} [Field F]
  [AddCommGroup P] [Module F P] [AddCommGroup V] [Module F V]
  [AddCommGroup Q] [Module F Q] [FiniteDimensional F V]

/-- Split the determinant along an invariant subspace presented by an injection and
its quotient presented by a surjection. -/
private theorem det_exact (A : Module.End F P) (B : Module.End F V) (C : Module.End F Q)
    (i : P →ₗ[F] V) (q : V →ₗ[F] Q) (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i = LinearMap.ker q)
    (hA : ∀ x, B (i x) = i (A x)) (hC : ∀ x, q (B x) = C (q x)) :
    LinearMap.det B = LinearMap.det A * LinearMap.det C := by
  have hW : q.ker ≤ q.ker.comap B := by
    intro x hx
    change q (B x) = 0
    rw [hC, LinearMap.mem_ker.mp hx, map_zero]
  rw [LinearMap.det_eq_det_mul_det q.ker B hW]
  congr 1
  · let e : P ≃ₗ[F] q.ker := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hex)
    rw [← LinearMap.det_conj A e]
    congr 1
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact Subtype.ext (hA y)
  · let e := q.quotKerEquivOfSurjective hq
    rw [← LinearMap.det_conj _ e]
    congr 1
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := hq x
    change e (q.ker.mapQ q.ker B hW (e.symm (q y))) = C (q y)
    rw [show e.symm (q y) = q.ker.mkQ y from q.quotKerEquivOfSurjective_symm_apply hq y]
    exact hC y

/-- An injective quotient action leaves the sequence exact after dividing the first
two terms by the respective kernels. -/
private theorem detModuloKernel_exact (A : Module.End F P) (B : Module.End F V)
    (C : Module.End F Q) (i : P →ₗ[F] V) (q : V →ₗ[F] Q)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : LinearMap.range i = LinearMap.ker q)
    (hA : ∀ x, B (i x) = i (A x)) (hC : ∀ x, q (B x) = C (q x))
    (hinj : Function.Injective C) :
    detModuloKernel B = detModuloKernel A * LinearMap.det C := by
  have hker : B.ker ≤ q.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply hinj
    rw [← hC, LinearMap.mem_ker.mp hx, map_zero, map_zero]
  let q' := B.ker.liftQ q hker
  let i' := A.ker.mapQ B.ker i (by
    intro x hx
    change B (i x) = 0
    rw [hA, LinearMap.mem_ker.mp hx, map_zero])
  unfold detModuloKernel
  refine det_exact _ _ _ i' q' ?_ ?_ ?_ ?_ ?_
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective A.ker x
    intro hy
    change (Submodule.Quotient.mk (i y) : V ⧸ B.ker) = 0 at hy
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker, hA] at hy
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    exact hi (hy.trans (map_zero i).symm)
  · intro x
    obtain ⟨y, rfl⟩ := hq x
    exact ⟨B.ker.mkQ y, rfl⟩
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective A.ker x
      change i y ∈ LinearMap.ker q
      rw [← hex]
      exact LinearMap.mem_range_self _ _
    · intro x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective B.ker x
      change y ∈ LinearMap.ker q → _
      rw [← hex]
      rintro ⟨z, rfl⟩
      exact ⟨A.ker.mkQ z, rfl⟩
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective A.ker x
    exact congrArg B.ker.mkQ (hA y)
  · intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective B.ker x
    exact hC y

end Exact

section Grading

variable {F V M U : Type*} [Field F] [CharZero F]
  [LieRing V] [LieAlgebra F V] [FiniteDimensional F V] [LieAlgebra.HasCentralRadical F V]
  [AddCommGroup M] [Module F M] [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- The Killing form presents the dual of the positive part as the quotient by
the nonnegative part, even when it is degenerate on the centre. -/
private theorem grading_exact (H : V) (E : ℤ → Submodule F V)
    (hE : ∀ n x, x ∈ E n ↔ ⁅H, x⁆ = (n : F) • x) (htop : ⨆ n, E n = ⊤)
    (m : M →ₗ[F] V) (i : U →ₗ[F] V) (hm : Function.Injective m) (hi : Function.Injective i)
    (hM : E 0 = LinearMap.range m) (hU : (⨆ n : ℕ, E ((n : ℤ) + 1)) = LinearMap.range i) :
    Function.Injective (m.coprod i) ∧ Function.Surjective (killingForm F V ∘ₗ i).flip ∧
      LinearMap.range (m.coprod i) = LinearMap.ker (killingForm F V ∘ₗ i).flip := by
  let P := LinearMap.range (m.coprod i)
  let N := ⨆ n : ℕ, E (-((n : ℤ) + 1))
  let q := (killingForm F V ∘ₗ i).flip
  have hpos (x : U) : i x ∈ ⨆ n : ℕ, E ((n : ℤ) + 1) := by
    rw [hU]
    exact LinearMap.mem_range_self _ _
  have hp : P = E 0 ⊔ ⨆ n : ℕ, E ((n : ℤ) + 1) := by
    rw [hM, hU, ← LinearMap.range_coprod]
  have hdisj : Disjoint (LinearMap.range m) (LinearMap.range i) := by
    have hind : iSupIndep E := by
      have heig : E = fun n : ℤ => (LieAlgebra.ad F V H).eigenspace (n : F) := by
        funext n
        ext x
        rw [hE, Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply]
      rw [heig]
      exact (Module.End.eigenspaces_iSupIndep (LieAlgebra.ad F V H)).comp Int.cast_injective
    rw [← hM, ← hU]
    apply Disjoint.mono_right _ (hind.disjoint_biSup (x := 0) (y := {n : ℤ | 0 < n}) (by simp))
    exact iSup_le fun n => le_iSup₂_of_le ((n : ℤ) + 1) (by simp) le_rfl
  refine ⟨?_, LinearMap.flip_surjective_iff₁.mpr ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ h
    change m x + i y = 0 at h
    have hx : m x = 0 := by
      apply Submodule.disjoint_def.mp hdisj _ (LinearMap.mem_range_self _ x)
      rw [eq_neg_of_add_eq_zero_left h]
      exact (LinearMap.range i).neg_mem (LinearMap.mem_range_self _ y)
    rw [hx, zero_add] at h
    exact Prod.ext (hm (hx.trans (map_zero m).symm)) (hi (h.trans (map_zero i).symm))
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply hi
    rw [map_zero]
    exact Weighted.LeviKillingPairing.eq_zero_of_killing_orthogonal H E hE htop (hpos x)
      fun y _ => LinearMap.congr_fun hx y
  -- All nonnegative weights are orthogonal to the positive weights.
  have horth (n : ℤ) (hn : 0 ≤ n) : E n ≤ q.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    refine LinearMap.ext fun y => ?_
    change killingForm F V (i y) x = 0
    refine Submodule.iSup_induction _ (motive := fun z => killingForm F V z x = 0)
      (hpos y) ?_ (by simp) (fun _ _ h₁ h₂ => by simp [h₁, h₂])
    intro a z hz
    have h := LieModule.traceForm_apply_lie_apply' F V V H z x
    rw [(hE _ z).mp hz, (hE _ x).mp hx, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul] at h
    have h' : (((a : ℤ) + 1 + n : ℤ) : F) * LieModule.traceForm F V V z x = 0 := by
      rw [Int.cast_add, add_mul, h, neg_add_cancel]
    exact (mul_eq_zero.mp h').resolve_left (Int.cast_ne_zero.mpr (by omega))
  have hle : P ≤ q.ker := by
    rw [hp]
    exact sup_le (horth 0 le_rfl) (iSup_le fun n => horth _ (by omega))
  refine le_antisymm hle ?_
  -- For the reverse inclusion use the opposite grading.
  have hsum : P ⊔ N = ⊤ := by
    rw [← htop, hp]
    apply le_antisymm
    · rw [htop]; exact le_top
    apply iSup_le
    intro n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · apply le_sup_of_le_right
      exact le_iSup_of_le (-n - 1).toNat (by rw [show -(((-n - 1).toNat : ℤ) + 1) = n by omega])
    · exact le_sup_of_le_left le_sup_left
    · apply le_sup_of_le_left
      apply le_sup_of_le_right
      exact le_iSup_of_le (n - 1).toNat (by rw [show ((n - 1).toNat : ℤ) + 1 = n by omega])
  intro x hx
  obtain ⟨p, hp', z, hz, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ P ⊔ N by rw [hsum]; exact Submodule.mem_top)
  have hqz : q z = 0 := by
    change q (p + z) = 0 at hx
    rwa [map_add, LinearMap.mem_ker.mp (hle hp'), zero_add] at hx
  have hz0 : z = 0 := by
    refine Weighted.LeviKillingPairing.eq_zero_of_killing_orthogonal (-H) (fun n => E (-n))
      (fun n x => by rw [hE, neg_lie, neg_eq_iff_eq_neg, Int.cast_neg, neg_smul]) ?_ hz ?_
    · refine Eq.trans ?_ htop
      exact (Equiv.neg ℤ).iSup_comp
    · intro y hy
      simp only [neg_neg, hU] at hy
      obtain ⟨a, rfl⟩ := hy
      rw [LieModule.traceForm_comm]
      exact LinearMap.congr_fun hqz a
  rwa [hz0, add_zero]

end Grading

section Factors

variable {F V M U : Type u} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup M] [Module F M] [FiniteDimensional F M]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]

/-- The operator on the quotient is contragredient to the radical action. Since the
radical has no fixed vectors, neither does the quotient. -/
private theorem movingDet_factor (B : Module.End F V) (D : Module.End F M)
    (A A' : Module.End F U) (m : M →ₗ[F] V) (i : U →ₗ[F] V) (K : V →ₗ[F] V →ₗ[F] F)
    (hj : Function.Injective (m.coprod i)) (hq : Function.Surjective (K ∘ₗ i).flip)
    (hex : LinearMap.range (m.coprod i) = LinearMap.ker (K ∘ₗ i).flip)
    (hm : ∀ x, B (m x) = m (D x)) (hi : ∀ x, B (i x) = i (A x))
    (hK : ∀ x y, K (B x) (B y) = K x y) (hinv : ∀ x, A (A' x) = x)
    (hinj : Function.Injective (LinearMap.id - A : Module.End F U)) :
    movingDet B = movingDet D * LinearMap.det (LinearMap.id - A) *
      LinearMap.det (LinearMap.id - A') := by
  have hinj' : Function.Injective (LinearMap.id - A' : Module.End F U) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    apply hinj
    rw [map_zero, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact ((congrArg A hx).trans (hinv x)).symm
  have hfirst : ∀ x, (LinearMap.id - B : Module.End F V) ((m.coprod i) x) =
      (m.coprod i) (((LinearMap.id - D).prodMap (LinearMap.id - A)) x) := by
    rintro ⟨x, y⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coprod_apply,
      LinearMap.prodMap_apply, map_add, map_sub, hm, hi]
  let q := (K ∘ₗ i).flip
  have hlast : ∀ x, q ((LinearMap.id - B : Module.End F V) x) = (LinearMap.id - A').dualMap (q x) := by
    intro x
    refine LinearMap.ext fun y => ?_
    change K (i y) (x - B x) = K (i (y - A' y)) x
    rw [map_sub, map_sub, map_sub, LinearMap.sub_apply]
    have h : B (i (A' y)) = i y := by rw [hi, hinv]
    exact congrArg (K (i y) x - ·) (by rw [← h, hK])
  change Weighted.detModuloKernel (LinearMap.id - B) =
    Weighted.detModuloKernel (LinearMap.id - D) * _ * _
  rw [detModuloKernel_exact _ _ _ _ _ hj hq hex hfirst hlast
    (LinearMap.dualMap_injective_of_surjective (LinearMap.injective_iff_surjective.mp hinj')),
    Weighted.LeviDiscriminant.detModuloKernel_prodMap _ _ hinj, LinearMap.det_dualMap]

/-- Pass from the two determinants to the positive square root of the modulus and
the full inverse-action Jacobian. -/
private theorem sqrt_factor [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (B : Module.End F V) (D : Module.End F M) (A A' : Module.End F U)
    (hinv : ∀ x, A (A' x) = x)
    (h : movingDet B = movingDet D * LinearMap.det (LinearMap.id - A) *
      LinearMap.det (LinearMap.id - A')) :
    sqrtMovingDet B = sqrtMovingDet D *
      (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearMap.det A)) : ℂ) *
      (LocalField.residueNormalizedAbsoluteValue F (LinearMap.det (LinearMap.id - A')) : ℂ) := by
  have e : LinearMap.id - A = (-1 : F) • (A ∘ₗ (LinearMap.id - A')) := by
    ext x
    change x - A x = (-1 : F) • A (x - A' x)
    rw [map_sub, hinv, neg_one_smul, neg_sub]
  rw [e, LinearMap.det_smul, LinearMap.det_comp] at h
  let v := LocalField.residueNormalizedAbsoluteValue F
  have habs : v (movingDet B) = v (movingDet D) * v (LinearMap.det A) *
      v (LinearMap.det (LinearMap.id - A')) ^ 2 := by
    rw [h, map_mul, map_mul, map_mul, map_mul, map_pow, AbsoluteValue.map_neg, map_one,
      one_pow, one_mul, sq, mul_assoc, mul_assoc, mul_assoc]
  unfold sqrtMovingDet
  rw [habs, Real.sqrt_mul (mul_nonneg (v.nonneg _) (v.nonneg _)),
    Real.sqrt_mul (v.nonneg _), Real.sqrt_sq (v.nonneg _), Complex.ofReal_mul,
    Complex.ofReal_mul]

end Factors

section Geometry

variable {F : Type u} [Field F] {G U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom U.X.hom]

private theorem differential_inv (a : G ≅ G) (x : Additive (lieKernel G F)) :
    Lie.targetMapLinear a.hom F (Lie.targetMapLinear a.inv F x) = x := by
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, Iso.inv_hom_id,
    ← Lie.targetMapLieHom_toLinearMap, Lie.targetMapLieHom_id]
  rfl

open scoped Lie.FieldLie in
private theorem differential_killing (a : G ≅ G) (x y : Additive (lieKernel G F)) :
    killingForm F (Additive (lieKernel G F))
      (Lie.targetMapLinear a.hom F x) (Lie.targetMapLinear a.hom F y) =
    killingForm F (Additive (lieKernel G F)) x y := by
  have h : Function.Bijective (Lie.targetMapLieHom a.hom F) :=
    ⟨Function.LeftInverse.injective (g := Lie.targetMapLinear a.inv F)
      (differential_inv a.symm), fun z => ⟨_, differential_inv a z⟩⟩
  exact LieAlgebra.killingForm_of_equiv_apply (LieEquiv.ofBijective _ h) x y

private theorem differential_square (a : G ≅ G) (b : U ≅ U) (j : U ⟶ G)
    (hsq : b.hom ≫ j = j ≫ a.hom) (x : Additive (lieKernel U F)) :
    Lie.targetMapLinear a.hom F (Lie.targetMapLinear j F x) =
      Lie.targetMapLinear j F (Lie.targetMapLinear b.hom F x) := by
  rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, ← hsq,
    Lie.targetMapLinear_comp, LinearMap.comp_apply]

/-- On the dual-number test scheme a fixed radical tangent lies in the intersection
of a unipotent subgroup and a torus. -/
private theorem radical_injective [LocallyOfFiniteType G.X.hom] (α : G ≅ G)
    (p : rationalPoints G) (g : SemisimpleModel α p) (ht : IsTorus (identityComponent g.Z))
    (a : U ≅ U) (j : U ⟶ G) (hj : IsClosedSubgroup j) (hu : IsUnipotent U)
    (hsq : a.hom ≫ j = j ≫ (adjointAt α p).hom) :
    Function.Injective (LinearMap.id - Lie.targetMapLinear a.hom F :
      Module.End F (Additive (lieKernel U F))) := by
  have hg : IsClosedSubgroup g.i := by
    obtain ⟨Z, z, hz, hzc⟩ := endomorphismFixedSubgroup_isClosedRepresentable (adjointAt α p).hom
    rw [← g.represents.isoOfIsRepresentedBy_hom_comp hz]
    exact (IsClosedSubgroup.of_iso (g.represents.isoOfIsRepresentedBy hz)).comp hzc
  have hinter := (unipotentMultiplicativeTriviality F).2.1 G U (identityComponent g.Z)
    j (identityComponentι g.Z ≫ g.i) hj
    ((IdentityComponent.isClosedSubgroup_identityComponentι g.Z).comp hg) hu ht.isMultiplicativeType
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
  have hfix : Lie.targetMapLinear j F x ∈ LinearMap.ker (LinearMap.id - adjointDifferential α p) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
      adjointDifferential, differential_square _ _ _ hsq, ← hx]
  rw [fixedTangent G α p g.Z g.i g.represents] at hfix
  obtain ⟨z, hz⟩ := hfix
  have hmem : (Lie.targetMapLinear j F x).toMul.val ∈
      (SubgroupFunctor.range j ⊓ SubgroupFunctor.range (identityComponentι g.Z ≫ g.i)).carrier _ :=
    ⟨SubgroupFunctor.mem_range.mpr ⟨x.toMul.val, rfl⟩,
     SubgroupFunctor.mem_range.mpr ⟨z.toMul.val, congrArg (fun w => w.toMul.val) hz⟩⟩
  rw [hinter, SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hmem
  let : Mono j.hom.hom := hj.mono_overHom
  apply Lie.targetMapLinear_injective j F
  rw [map_zero]
  exact Additive.toMul.injective (Subtype.ext hmem)

end Geometry

open scoped PointInstances

private theorem levi_square {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {α : G ≅ G} {β : M ≅ M} (L : LeviCoordinates α β)
    (y : rationalPoints M) :
    (adjointAt β y).hom ≫ (L.levi ≫ L.incl) =
      (L.levi ≫ L.incl) ≫ (adjointAt α (L.chart.j y)).hom := by
  rw [L.origin, L.points, rationalPoints.map_apply, adjointAt, Iso.trans_hom, Category.assoc,
    innerIso_hom_comp, ← Category.assoc, L.twist]
  simp only [adjointAt, Iso.trans_hom, innerIso_mul_hom, Category.assoc]

end LeviDiscriminant

open LeviDiscriminant
open scoped Lie.FieldLie PointInstances

set_option maxHeartbeats 1600000 in
/-- Comparison of the two moving discriminants at a toral twisted Levi point. -/
theorem leviDiscriminant : LeviDiscriminantStatement.{u} := by
  intro F _ _ _ _ _ G M _ _ _ _ _ _ α β L y hy
  obtain ⟨g, ht⟩ := hy.2
  let : IsAffineHom L.P.X.hom := L.rational.isAffineHom
  have hM := L.rational.isClosedSubgroup.comp L.parabolic.isClosedSubgroup
  have hU := L.unipotent.1.isClosedSubgroup.comp L.parabolic.isClosedSubgroup
  let : Mono (L.levi ≫ L.incl).hom.hom := hM.mono_overHom
  let : Mono (L.radical ≫ L.incl).hom.hom := hU.mono_overHom
  obtain ⟨ψ, _, _, hzero, hpos, _⟩ := leviCocharacterLieWeights F G L.P M L.U
    L.incl L.radical L.levi L.reductive L.parabolic L.unipotent L.rational
  let χ := ψ ≫ L.levi ≫ L.incl
  have := Lie.hasCentralRadical_of_isConnectedReductive G L.reductive
  obtain ⟨hj, hq, hex⟩ := grading_exact (Lie.cocharacterLieVector χ)
    (fun n => weightSpace χ (Gm.powerHom _ n)) (Lie.mem_weightSpace_powerHom_iff χ)
    (Lie.iSup_weightSpace_powerHom_eq_top χ) _ _
    (Lie.targetMapLinear_injective (L.levi ≫ L.incl) F)
    (Lie.targetMapLinear_injective (L.radical ≫ L.incl) F) hzero hpos
  have hinj := radical_injective α (L.chart.j y) g ht (L.action y) (L.radical ≫ L.incl)
    hU L.unipotent.1.isUnipotent (L.square y)
  have hdet := movingDet_factor (adjointDifferential α (L.chart.j y)) (adjointDifferential β y)
    (Lie.targetMapLinear (L.action y).hom F) (Lie.targetMapLinear (L.action y).inv F)
    _ _ (killingForm F (Additive (lieKernel G F))) hj hq hex
    (differential_square _ _ _ (levi_square L y)) (differential_square _ _ _ (L.square y))
    (differential_killing (adjointAt α (L.chart.j y))) (differential_inv (L.action y)) hinj
  unfold sqrtDiscriminant LeviCoordinates.modulus LeviCoordinates.jac
  have hv (x : F) : (Real.toNNReal (LocalField.residueNormalizedAbsoluteValue F x) : ℝ) =
      LocalField.residueNormalizedAbsoluteValue F x :=
    Real.coe_toNNReal _ ((LocalField.residueNormalizedAbsoluteValue F).nonneg x)
  rw [hv, hv]
  exact sqrt_factor _ _ _ _ (differential_inv (L.action y)) hdet

end Langlands.Endoscopy.SimultaneousTransfer
