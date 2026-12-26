import Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferential
import Langlands.Endoscopy.Weighted.DiagramTorusProof
import Langlands.Endoscopy.Weighted.DiagramLieCoverTorus
import Langlands.GroupScheme.Lie.CocharacterTangent
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Absolute.RegularPerturbation

/-! # The unramified diagram on geometric torus Lie algebras: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme Nonstandard

universe v

namespace DiagramUnramifiedDifferentialProof

set_option backward.isDefEq.respectTransparency false

section Torus

variable {F : Type} [Field F] {K : Type} [Field K] [Algebra F K]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The base change of an affine torus is affine. -/
instance baseChangeAffine [IsAffineHom T.toGrp.X.hom] :
    IsAffineHom ((𝕋).obj T).toGrp.X.hom := by
  change IsAffineHom (Limits.pullback.snd T.toGrp.X.hom (algebraBaseMap F K))
  infer_instance

/-- The tangent vector of a geometric cocharacter, read in the Lie
algebra of the original torus with coefficients in `K`. -/
def tan (y : cocharacterLattice ((𝕋).obj T)) : Additive (lieKernel T.toGrp K) :=
  Additive.ofMul (Lie.kernelBaseChangeEquiv F K T.toGrp K (Lie.cocharacterTangent y))

/-- Tangent vectors of cocharacters turn sums of cocharacters into products. -/
theorem cocharacterTangent_add (y z : cocharacterLattice ((𝕋).obj T)) :
    Lie.cocharacterTangent (k := K) (y + z) =
      Lie.cocharacterTangent y * Lie.cocharacterTangent z :=
  Subtype.ext (congrArg Additive.toMul
    (map_add (GroupScheme.evalHom _ _ _ (Lie.gmInfinitesimal (1 : K)).val) y z))

/-- `tan` as an additive map. -/
def tanHom [IsAffineHom T.toGrp.X.hom] :
    cocharacterLattice ((𝕋).obj T) →+ Additive (lieKernel T.toGrp K) :=
  AddMonoidHom.mk' tan fun y z => congrArg Additive.ofMul
    ((congrArg (Lie.kernelBaseChangeEquiv F K T.toGrp K) (cocharacterTangent_add y z)).trans
      ((Lie.kernelBaseChangeEquiv F K T.toGrp K).map_mul _ _))

/-- `tan` as a `ℤ`-linear map. -/
def tanLinear [IsAffineHom T.toGrp.X.hom] :
    cocharacterLattice ((𝕋).obj T) →ₗ[ℤ] Additive (lieKernel T.toGrp K) :=
  (tanHom (F := F) (K := K) (T := T)).toIntLinearMap

theorem dgd_smul [IsAffineHom T.toGrp.X.hom] (χ : characterLattice ((𝕋).obj T)) (c : K)
    (Y : Additive (lieKernel T.toGrp K)) :
    diagramGeometricDifferential K T χ (c • Y) = c * diagramGeometricDifferential K T χ Y := by
  unfold diagramGeometricDifferential
  have h1 : (c • Y).toMul = lieKernelScale T.toGrp c Y.toMul := rfl
  have h2 : (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm (lieKernelScale T.toGrp c Y.toMul) =
      lieKernelScale _ c ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm Y.toMul) := by
    apply (Lie.kernelBaseChangeEquiv F K T.toGrp K).injective
    rw [MulEquiv.apply_symm_apply, Lie.kernelBaseChangeEquiv_scale, MulEquiv.apply_symm_apply]
  rw [h1, h2]
  exact DiagramLieCoverTorus.coord_scale c _ χ

/-- The coefficient of the infinitesimal parameter as a `K`-linear form. -/
def dgdLinear [IsAffineHom T.toGrp.X.hom] (χ : characterLattice ((𝕋).obj T)) :
    Additive (lieKernel T.toGrp K) →ₗ[K] K where
  toFun := diagramGeometricDifferential K T χ
  map_add' Y Z := by
    have h := DiagramLieCoverTorus.coord_mul
      ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm Y.toMul)
      ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm Z.toMul) χ
    rw [← (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm.map_mul] at h
    exact h
  map_smul' := dgd_smul χ

theorem dgd_add [IsAffineHom T.toGrp.X.hom] (χ : characterLattice ((𝕋).obj T))
    (Y Z : Additive (lieKernel T.toGrp K)) :
    diagramGeometricDifferential K T χ (Y + Z) =
      diagramGeometricDifferential K T χ Y + diagramGeometricDifferential K T χ Z :=
  (dgdLinear χ).map_add Y Z

theorem dgd_zero [IsAffineHom T.toGrp.X.hom] (χ : characterLattice ((𝕋).obj T)) :
    diagramGeometricDifferential K T χ 0 = 0 :=
  (dgdLinear χ).map_zero

theorem dgd_tan (χ : characterLattice ((𝕋).obj T)) (y : cocharacterLattice ((𝕋).obj T)) :
    diagramGeometricDifferential K T χ (tan y) = (latticePairing _ χ y : K) := by
  unfold diagramGeometricDifferential tan
  rw [toMul_ofMul, MulEquiv.symm_apply_apply]
  exact Lie.characterValue_cocharacterTangent_snd χ y

/-- The `K`-linear extension of `tan`. -/
def tanExt [IsAffineHom T.toGrp.X.hom] :
    K ⊗[ℤ] cocharacterLattice ((𝕋).obj T) →ₗ[K] Additive (lieKernel T.toGrp K) :=
  LinearMap.liftBaseChange K tanLinear

/-- The pairing with a geometric character, extended to `K`. -/
def pairExt (χ : characterLattice ((𝕋).obj T)) :
    K ⊗[ℤ] cocharacterLattice ((𝕋).obj T) →ₗ[K] K :=
  LinearMap.liftBaseChange K ((Algebra.linearMap ℤ K) ∘ₗ latticePairing _ χ)

theorem dgd_tanExt [IsAffineHom T.toGrp.X.hom] (χ : characterLattice ((𝕋).obj T))
    (v : K ⊗[ℤ] cocharacterLattice ((𝕋).obj T)) :
    diagramGeometricDifferential K T χ (tanExt v) = pairExt χ v := by
  induction v using TensorProduct.inductionOn with
  | tmul c y =>
    rw [tanExt, LinearMap.liftBaseChange_tmul, dgd_smul, pairExt, LinearMap.liftBaseChange_tmul]
    change c * diagramGeometricDifferential K T χ (tan y) = c • algebraMap ℤ K (latticePairing _ χ y)
    rw [dgd_tan, smul_eq_mul, eq_intCast (algebraMap ℤ K)]
  | add v w hv hw => rw [LinearMap.map_add, dgd_add, hv, hw, LinearMap.map_add]

/-- Postcomposition with a rational map on tangent vectors of cocharacters. -/
theorem target_tan [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom]
    (r : T.toGrp ⟶ U.toGrp) (u : cocharacterLattice ((𝕋).obj T)) :
    Lie.targetMapLinear r K (tan u) =
      tan (diagramPush (T := T) (U := U) ((GroupScheme.baseChange (algebraBaseMap F K)).map r) u) := by
  let q : (𝕋).obj T ⟶ (𝕋).obj U :=
    Additive.ofMul ((GroupScheme.baseChange (algebraBaseMap F K)).map r)
  have h := Lie.kernelBaseChangeEquiv_target (k := F) (K := K) r (A := K)
    (Lie.cocharacterTangent u)
  have h2 := congrArg (Lie.kernelBaseChangeEquiv F K U.toGrp K)
    (Lie.cocharacterTangent_comp (k := K) u q)
  have hp : diagramPush (T := T) (U := U) ((GroupScheme.baseChange (algebraBaseMap F K)).map r) u =
      u ≫ q := rfl
  rw [hp]
  exact congrArg Additive.ofMul (h.symm.trans h2)

end Torus

section Target

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

theorem targetMapLinear_comp {G H L : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom]
    (f : G ⟶ H) (g : H ⟶ L) (x : Additive (lieKernel G A)) :
    Lie.targetMapLinear g A (Lie.targetMapLinear f A x) = Lie.targetMapLinear (f ≫ g) A x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  exact Category.assoc _ _ _

theorem targetMapLinear_nsmul {W : CommGroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom W.toGrp.X.hom] (n : ℕ) (x : Additive (lieKernel W.toGrp A)) :
    Lie.targetMapLinear (CommGroupScheme.groupHom (n • 𝟙 W)) A x = (n : A) • x := by
  rw [Nat.cast_smul_eq_nsmul]
  apply Additive.toMul.injective
  apply Subtype.ext
  have h := congrArg Additive.toMul
    (map_nsmul (GroupScheme.evalHom W.toGrp W.toGrp _ x.toMul.val) n (𝟙 W))
  have h1 : Additive.toMul (GroupScheme.evalHom W.toGrp W.toGrp _ x.toMul.val (𝟙 W)) =
      x.toMul.val := by
    change x.toMul.val ≫ (CommGroupScheme.groupHom (𝟙 W)).hom.hom = x.toMul.val
    exact Category.comp_id _
  rw [toMul_nsmul] at h
  refine h.trans ((congrArg (· ^ n) h1).trans ?_)
  exact (SubmonoidClass.coe_pow x.toMul n).symm

end Target

section Comparison

attribute [local instance] DiagramReferenceCoordinates.affineSource
  DiagramReferenceCoordinates.affineTarget DiagramReferenceCoordinates.affineFixed

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {A A' : BasedDatum.{0,0,0}} {C : DiagramReferenceCoordinates D A A'}
  {Q : DiagramUnramified O ε} (P : C.Comparison Q)

local notation "Ω" => SeparableClosure F
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

theorem splitB : IsSplitTorus ((𝕋).obj Q.pair.B).toGrp :=
  GaloisPinningData.isSplitTorus_separableClosure Q.pair.B Q.pair.maxB.1

theorem splitW : IsSplitTorus ((𝕋).obj Q.torus.W).toGrp :=
  GaloisPinningData.isSplitTorus_separableClosure Q.torus.W Q.torus.maximal.1

/-- The cocharacter map of the endoscopic torus as a linear equivalence. -/
def endoEquiv : cocharacterLattice ((𝕋).obj Q.pair.B) ≃ₗ[ℤ] A'.Y :=
  LinearEquiv.ofBijective (C.endoscopic Q) P.bijective

/-- Characters of the endoscopic torus dual to `C.endoscopic Q`. -/
def endoChar : A'.X ≃ₗ[ℤ] characterLattice ((𝕋).obj Q.pair.B) :=
  letI := (splitB (Q := Q)).isPerfPair_latticePairing
  A'.datum.toLinearMap.toPerfPair.trans
    ((endoEquiv P).dualMap.trans (latticePairing ((𝕋).obj Q.pair.B)).toPerfPair.symm)

theorem endoChar_pair (χ : A'.X) (u : cocharacterLattice ((𝕋).obj Q.pair.B)) :
    latticePairing _ (endoChar P χ) u = A'.datum.toLinearMap χ (C.endoscopic Q u) := by
  have := (splitB (Q := Q)).isPerfPair_latticePairing
  have h := (latticePairing ((𝕋).obj Q.pair.B)).toPerfPair.apply_symm_apply
    ((endoEquiv P).dualMap (A'.datum.toLinearMap.toPerfPair χ))
  exact LinearMap.congr_fun h u

/-- Characters of the neutral fixed torus dual to `C.fixed Q`. -/
def fixedChar : A.X →ₗ[ℤ] characterLattice ((𝕋).obj Q.torus.W) :=
  letI := (splitW (Q := Q)).isPerfPair_latticePairing
  (latticePairing ((𝕋).obj Q.torus.W)).toPerfPair.symm.toLinearMap ∘ₗ
    (LinearMap.lcomp ℤ ℤ (C.fixed Q)) ∘ₗ A.datum.toLinearMap

theorem fixedChar_pair (χ : A.X) (u : cocharacterLattice ((𝕋).obj Q.torus.W)) :
    latticePairing _ (fixedChar (Q := Q) (C := C) χ) u = A.datum.toLinearMap χ (C.fixed Q u) := by
  have := (splitW (Q := Q)).isPerfPair_latticePairing
  have h := (latticePairing ((𝕋).obj Q.torus.W)).toPerfPair.apply_symm_apply
    ((LinearMap.lcomp ℤ ℤ (C.fixed Q)) (A.datum.toLinearMap χ))
  exact LinearMap.congr_fun h u

/-- Scalar extension of `endoEquiv`. -/
def endoK : Ω ⊗[ℤ] cocharacterLattice ((𝕋).obj Q.pair.B) ≃ₗ[Ω] Ω ⊗[ℤ] A'.Y :=
  (endoEquiv P).baseChange ℤ Ω _ _

theorem toral_endoK (χ : A'.X) (v : Ω ⊗[ℤ] cocharacterLattice ((𝕋).obj Q.pair.B)) :
    diagramToralPoint A' Ω (endoK P v) χ = pairExt (endoChar P χ) v := by
  induction v using TensorProduct.inductionOn with
  | tmul c u =>
    rw [endoK, LinearEquiv.baseChange_tmul, DiagramLieCoverLattice.toral_tmul, pairExt,
      LinearMap.liftBaseChange_tmul, LinearMap.comp_apply, endoChar_pair]
    change c * ((A'.datum.toLinearMap χ (C.endoscopic Q u) : ℤ) : Ω) =
      c • algebraMap ℤ Ω (A'.datum.toLinearMap χ (C.endoscopic Q u))
    rw [smul_eq_mul, eq_intCast (algebraMap ℤ Ω)]
  | add v w hv hw =>
    rw [LinearEquiv.map_add, LinearMap.map_add, LinearMap.add_apply, hv, hw, LinearMap.map_add]

theorem tanExtB_injective (P : C.Comparison Q) :
    Function.Injective (tanExt (K := Ω) (T := Q.pair.B)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  apply (endoK P).injective
  rw [LinearEquiv.map_zero]
  apply DiagramLieCoverLattice.toral_injective (D := A') (K := Ω)
  rw [LinearMap.map_zero]
  apply LinearMap.ext
  intro χ
  rw [toral_endoK, ← dgd_tanExt, hv, dgd_zero, LinearMap.zero_apply]

theorem tanExtB_surjective :
    Function.Surjective (tanExt (K := Ω) (T := Q.pair.B)) := by
  intro Y
  let e := Lie.kernelBaseChangeLinearEquiv F Ω Q.pair.B.toGrp Ω
  have hle : Submodule.span Ω (Set.range fun y : cocharacterLattice ((𝕋).obj Q.pair.B) =>
      Additive.ofMul (Lie.cocharacterTangent (k := Ω) y)) ≤
      (LinearMap.range (tanExt (K := Ω) (T := Q.pair.B))).comap e.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact ⟨1 ⊗ₜ y, by rw [tanExt, LinearMap.liftBaseChange_one_tmul]; rfl⟩
  rw [Lie.span_cocharacterTangent (splitB (Q := Q))] at hle
  obtain ⟨v, hv⟩ := hle (Submodule.mem_top (x := e.symm Y))
  exact ⟨v, hv.trans (e.apply_symm_apply Y)⟩

/-- The tangent identification of `K ⊗ A'.Y` with the Lie algebra of the
endoscopic torus. -/
def tangentEquiv : (Ω ⊗[ℤ] A'.Y) ≃ₗ[Ω] Additive (lieKernel Q.pair.B.toGrp Ω) :=
  (endoK P).symm.trans (LinearEquiv.ofBijective (tanExt (K := Ω) (T := Q.pair.B))
    ⟨tanExtB_injective P, tanExtB_surjective⟩)

theorem tangentEquiv_apply (y : Ω ⊗[ℤ] A'.Y) :
    tangentEquiv P y = tanExt ((endoK P).symm y) := rfl

theorem period_ne_zero : (P.n : Ω) ≠ 0 :=
  Nat.cast_ne_zero.mpr P.quotient.positive.ne'

/-- The differential of the norm inverse divided by the period. -/
def inverseLinear :
    Additive (lieKernel Q.pair.B.toGrp Ω) →ₗ[Ω] Additive (lieKernel Q.torus.W.toGrp Ω) where
  toFun x := (P.n : Ω)⁻¹ • Lie.targetMapLinear P.R.r Ω x
  map_add' x y := by
    show (P.n : Ω)⁻¹ • Lie.targetMapLinear P.R.r Ω (x + y) =
      (P.n : Ω)⁻¹ • Lie.targetMapLinear P.R.r Ω x + (P.n : Ω)⁻¹ • Lie.targetMapLinear P.R.r Ω y
    rw [LinearMap.map_add, smul_add]
  map_smul' c x := by
    show (P.n : Ω)⁻¹ • Lie.targetMapLinear P.R.r Ω (c • x) =
      (RingHom.id Ω) c • ((P.n : Ω)⁻¹ • Lie.targetMapLinear P.R.r Ω x)
    rw [LinearMap.map_smul, RingHom.id_apply, smul_comm]

/-- The inverse of the differential of the fixed-to-quotient isogeny. -/
def inverseEquiv :
    Additive (lieKernel Q.pair.B.toGrp Ω) ≃ₗ[Ω] Additive (lieKernel Q.torus.W.toGrp Ω) :=
  LinearEquiv.ofLinearMap (inverseLinear P)
    (Lie.targetMapLinear (Q.torus.w ≫ Q.pair.π) Ω)
    (by
      apply LinearMap.ext
      intro x
      show (P.n : Ω)⁻¹ • Lie.targetMapLinear P.R.r Ω
        (Lie.targetMapLinear (Q.torus.w ≫ Q.pair.π) Ω x) = x
      rw [targetMapLinear_comp, P.R.left, targetMapLinear_nsmul, smul_smul,
        inv_mul_cancel₀ (period_ne_zero P), one_smul])
    (by
      apply LinearMap.ext
      intro x
      show Lie.targetMapLinear (Q.torus.w ≫ Q.pair.π) Ω
        ((P.n : Ω)⁻¹ • Lie.targetMapLinear P.R.r Ω x) = x
      rw [LinearMap.map_smul, targetMapLinear_comp, P.R.right, targetMapLinear_nsmul, smul_smul,
        inv_mul_cancel₀ (period_ne_zero P), one_smul])

theorem inverseEquiv_apply (x : Additive (lieKernel Q.pair.B.toGrp Ω)) :
    inverseEquiv P x = ((P.n : Ω)⁻¹) • Lie.targetMapLinear P.R.r Ω x := rfl

theorem forward :
    (inverseEquiv P).symm.toLinearMap = Lie.targetMapLinear (Q.torus.w ≫ Q.pair.π) Ω := rfl

theorem rational (Y : Additive (lieKernel Q.pair.B.toGrp F)) :
    inverseEquiv P (lieKernelMapLinear Q.pair.B.toGrp (Algebra.ofId F Ω) Y) =
      lieKernelMapLinear Q.torus.W.toGrp (Algebra.ofId F Ω) (P.R.j Y) := by
  have hY : Y = Lie.targetMapLinear (Q.torus.w ≫ Q.pair.π) F (P.R.j Y) := by
    rw [← P.R.forward]
    exact (P.R.j.symm_apply_apply Y).symm
  conv_lhs => rw [hY]
  rw [← lieKernelTargetLinear_map, ← forward P]
  exact (inverseEquiv P).apply_symm_apply _

theorem evalB (y : Ω ⊗[ℤ] A'.Y) (χ : A'.X) :
    diagramGeometricDifferential Ω Q.pair.B (endoChar P χ) (tangentEquiv P y) =
      diagramToralPoint A' Ω y χ := by
  rw [tangentEquiv_apply, dgd_tanExt, ← toral_endoK, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
theorem evalW (J : Ω ⊗[ℤ] A'.Y →ₗ[Ω] Ω ⊗[ℤ] A.Y)
    (hJ : IsDiagramInverse (D := A) (D' := A') Ω C.θ C.projection J)
    (y : Ω ⊗[ℤ] A'.Y) (χ : A.X) :
    diagramGeometricDifferential Ω Q.torus.W (fixedChar (Q := Q) (C := C) χ)
        (inverseEquiv P (tangentEquiv P y)) =
      diagramToralPoint A Ω (J y) χ := by
  have hn0 : (P.n : Ω) ≠ 0 := period_ne_zero P
  obtain ⟨j, hj, hjn⟩ := P.normalized Ω
  have huniq := ((diagramTorus.{0} C.θ P.n C.projection P.quotient).2.2 Ω
    (isUnit_iff_ne_zero.mpr hn0)).1
  obtain rfl : J = j := huniq.unique hJ hj
  have hone : ∀ y' : A'.Y,
      diagramGeometricDifferential Ω Q.torus.W (fixedChar (Q := Q) (C := C) χ)
          (inverseEquiv P (tangentEquiv P ((1 : Ω) ⊗ₜ[ℤ] y'))) =
        diagramToralPoint A Ω (J ((1 : Ω) ⊗ₜ[ℤ] y')) χ := by
    intro y'
    obtain ⟨u, rfl⟩ := P.bijective.2 y'
    have ht : tangentEquiv P ((1 : Ω) ⊗ₜ[ℤ] C.endoscopic Q u) = tan u := by
      rw [tangentEquiv_apply, endoK, LinearEquiv.baseChange_symm_tmul, tanExt,
        LinearMap.liftBaseChange_one_tmul]
      change tan ((endoEquiv P).symm ((endoEquiv P) u)) = tan u
      rw [LinearEquiv.symm_apply_apply]
    have hJu : J ((1 : Ω) ⊗ₜ[ℤ] C.endoscopic Q u) = ((P.n : Ω)⁻¹) • ((1 : Ω) ⊗ₜ[ℤ]
        C.fixed Q (diagramPush ((GroupScheme.baseChange (algebraBaseMap F Ω)).map P.R.r) u)) := by
      rw [← hjn u, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    rw [ht, inverseEquiv_apply, target_tan, dgd_smul, dgd_tan, fixedChar_pair, hJu,
      LinearMap.map_smul, LinearMap.smul_apply, DiagramLieCoverLattice.toral_tmul, one_mul,
      smul_eq_mul]
  induction y using TensorProduct.inductionOn with
  | tmul c y' =>
    have hc : c ⊗ₜ[ℤ] y' = c • ((1 : Ω) ⊗ₜ[ℤ] y') := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, LinearEquiv.map_smul, LinearEquiv.map_smul, dgd_smul, hone, LinearMap.map_smul,
      LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
  | add v w hv hw =>
    rw [LinearEquiv.map_add, LinearEquiv.map_add, dgd_add, hv, hw, LinearMap.map_add,
      LinearMap.map_add, LinearMap.add_apply]

/-- The inverse differential attached to a comparison. -/
def differential : DiagramReferenceCoordinates.Differential P where
  endoChar := (endoChar P).toAddEquiv
  fixedChar := (fixedChar (Q := Q) (C := C)).toAddMonoidHom
  pairB := endoChar_pair P
  pairW := fixedChar_pair (Q := Q) (C := C)
  tangent := tangentEquiv P
  inverse := inverseEquiv P
  forward := forward P
  rational := rational P
  evalB := evalB P
  evalW := evalW P

end Comparison

end DiagramUnramifiedDifferentialProof

/-- Every comparison in cocharacter coordinates gives the geometric inverse
differential. -/
theorem diagramUnramifiedDifferential : DiagramUnramifiedDifferentialStatement.{v} := by
  intro F _ _ _ _ _ D Z X B O ε Q A A' C P
  exact ⟨DiagramUnramifiedDifferentialProof.differential P⟩

end Langlands.Endoscopy.Weighted
