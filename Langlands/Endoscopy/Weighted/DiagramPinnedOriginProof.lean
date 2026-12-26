import Langlands.Endoscopy.Weighted.DiagramPinnedOrigin
import Langlands.Endoscopy.Weighted.CorootCorrectionProof
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.Endoscopy.Weighted.CentralizerModelReductionProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteGalois
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.RelativeLevi.ParabolicClosedProof

/-! # Proof of `DiagramPinnedOriginStatement` -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable

universe u v w

attribute [local instance] twistedLeviTopology

namespace DiagramPinnedOriginProof

section Points

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- Homomorphisms of group schemes commute with the Galois action on geometric points. -/
theorem target_smul {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    (σ : Ω ≃ₐ[F] Ω) (x : G.affinePoints 𝔸) :
    G.affinePointsTarget f 𝔸 (σ • x) = σ • G.affinePointsTarget f 𝔸 x := by
  change (_ ≫ x) ≫ f.hom.hom = _ ≫ x ≫ f.hom.hom
  rw [Category.assoc]

/-- A homomorphism whose underlying morphism is a monomorphism is injective on points. -/
theorem target_injective {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)
    [Mono f.hom.hom] : Function.Injective (G.affinePointsTarget f 𝔸) := fun _ _ h =>
  (cancel_mono f.hom.hom).mp h

/-- An isomorphism of group schemes is surjective on points. -/
theorem target_surjective {G : GroupScheme (Spec (CommRingCat.of F))} (f : G ≅ G) :
    Function.Surjective (G.affinePointsTarget f.hom 𝔸) := fun y => by
  refine ⟨G.affinePointsTarget f.inv 𝔸 y, ?_⟩
  simp only [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
    Grp.id_hom_hom, Category.comp_id]

/-- Points of a composite are computed in two steps. -/
theorem target_comp {G H K : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H) (g : H ⟶ K)
    (x : G.affinePoints 𝔸) :
    G.affinePointsTarget (f ≫ g) 𝔸 x = H.affinePointsTarget g 𝔸 (G.affinePointsTarget f 𝔸 x) := by
  change x ≫ (f ≫ g).hom.hom = (x ≫ f.hom.hom) ≫ g.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

/-- A commutative square of homomorphisms commutes on points. -/
theorem target_comm {G₁ G₂ G₃ G₄ : GroupScheme (Spec (CommRingCat.of F))} {f : G₁ ⟶ G₂}
    {g : G₂ ⟶ G₄} {h : G₁ ⟶ G₃} {k : G₃ ⟶ G₄} (w : f ≫ g = h ≫ k) (x : G₁.affinePoints 𝔸) :
    G₂.affinePointsTarget g 𝔸 (G₁.affinePointsTarget f 𝔸 x) =
      G₃.affinePointsTarget k 𝔸 (G₁.affinePointsTarget h 𝔸 x) := by
  rw [← target_comp, ← target_comp, w]

end Points

/-- Suppose `s` and `f` are surjective endomorphisms. If `f = int(t) ∘ g` and `s` commutes
with `f` and `g`, then `s(t) t⁻¹` is central. -/
theorem central_of_conj {A : Type*} [Group A] (s f g : A →* A) (hs : Function.Surjective s)
    (hf : Function.Surjective f) (t : A) (h : ∀ x, f x = t * g x * t⁻¹)
    (hsf : ∀ x, s (f x) = f (s x)) (hsg : ∀ x, s (g x) = g (s x)) :
    s t * t⁻¹ ∈ Subgroup.center A := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨y, rfl⟩ := hf x
  obtain ⟨z, rfl⟩ := hs y
  have he : f (s z) = s t * g (s z) * (s t)⁻¹ := by
    rw [← hsf, h, map_mul, map_mul, map_inv, hsg]
  calc
    _ = s t * g (s z) * t⁻¹ := by rw [he]; group
    _ = _ := by rw [h]; group

section Unramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "L₀" => inertiaFixedField F

/-- The geometric point of a point over the maximal unramified extension. -/
def geometric (H : GroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints (baseChanged F L₀ H) →* H.affinePoints 𝔸 :=
  (H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).comp
    (baseChangeCoeffEquiv F L₀ H).toMonoidHom

theorem geometric_map {H K : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ K)
    (x : rationalPoints (baseChanged F L₀ H)) :
    geometric K (rationalPoints.map ((GroupScheme.baseChange (baseMap F L₀)).map f) x) =
      H.affinePointsTarget f 𝔸 (geometric H x) := by
  rw [geometric, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, baseChangeCoeffEquiv_map]
  exact DFunLike.congr_fun (H.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (inertiaFixedField F).val)) _

/-- The Galois action on geometric points restricts to the action on `F^nr`. -/
theorem smul_geometric (H : GroupScheme (Spec (CommRingCat.of F))) (σ : Ω ≃ₐ[F] Ω)
    (x : rationalPoints (baseChanged F L₀ H)) :
    σ • geometric H x =
      geometric H (rationalConjugate F L₀ H (σ.restrictNormal L₀) x) := by
  rw [geometric, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    baseChangeCoeffEquiv_rationalConjugate]
  change H.affinePointMap (CommAlgCat.ofHom σ.toAlgHom) (H.affinePointMap _ _) =
    H.affinePointMap _ (H.affinePointMap (CommAlgCat.ofHom (σ.restrictNormal L₀).toAlgHom) _)
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← MonoidHom.comp_apply,
    ← affinePointMap_comp]
  congr 2
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun a => ?_
  exact (AlgEquiv.restrictNormal_commutes σ L₀ a).symm

/-- Inertia fixes the geometric points coming from `F^nr`. -/
theorem inertia_smul_geometric (H : GroupScheme (Spec (CommRingCat.of F)))
    (τ : separableInertia F) (x : rationalPoints (baseChanged F L₀ H)) :
    τ.val • geometric H x = geometric H x := by
  rw [geometric, MonoidHom.comp_apply]
  change H.affinePointMap (CommAlgCat.ofHom τ.val.toAlgHom)
    (H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val) _) = _
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
  have hc : CommAlgCat.ofHom (inertiaFixedField F).val ≫ CommAlgCat.ofHom τ.val.toAlgHom =
      CommAlgCat.ofHom (inertiaFixedField F).val := by
    apply CommAlgCat.hom_ext
    refine AlgHom.ext fun a => ?_
    exact (mem_inertiaFixedField_iff F a.val).mp a.property τ.val τ.property
  rw [hc]

/-- The geometric constant point of a point over `F^nr`. -/
theorem affineBaseChangeEquiv_constantPoint (H : GroupScheme (Spec (CommRingCat.of F)))
    (g : rationalPoints (baseChanged F L₀ H)) :
    GroupScheme.Lie.affineBaseChangeEquiv F L₀ H Ω ((baseChanged F L₀ H).constantPoint g
      ((algSpec (CommRingCat.of L₀)).obj (op (CommAlgCat.of L₀ Ω)))) = geometric H g := by
  apply Over.OverMorphism.ext
  rw [GroupScheme.Lie.affineBaseChangeEquiv_left, geometric, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, affinePointMap_apply, Over.comp_left, baseChangeCoeffEquiv_left]
  rfl

end Unramified

section Model

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  (T : TwistedLeviModel B U m)

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "L₀" => inertiaFixedField F

/-- The correction of the pinning, as a geometric point of the ambient group. -/
abbrev correction : G.affinePoints 𝔸 :=
  geometric G (rationalPoints.map T.pinning.pin.inclusion T.pinning.t)

/-- On geometric points the pinned automorphism is the inner twist of `δ` by the correction. -/
theorem pinned_action (x : G.affinePoints 𝔸) :
    G.affinePointsTarget T.pinning.θ.asIso.hom 𝔸 x =
      correction T * G.affinePointsTarget T.δ.hom 𝔸 x * (correction T)⁻¹ := by
  let BC := GroupScheme.baseChange (baseMap F L₀)
  let e := GroupScheme.Lie.affineBaseChangeEquiv F L₀ G Ω
  obtain ⟨y, rfl⟩ := e.surjective x
  have hiso : BC.map T.pinning.θ.asIso.hom = BC.map T.δ.hom ≫
      ((baseChanged F L₀ G).innerIso (rationalPoints.map T.pinning.pin.inclusion T.pinning.t)).hom :=
    congrArg Iso.hom (T.pinning.lift.symm.trans T.pinning.correction)
  rw [affinePointsTarget_apply, affinePointsTarget_apply,
    ← GroupScheme.Lie.affineBaseChangeEquiv_target, ← GroupScheme.Lie.affineBaseChangeEquiv_target]
  change e (y ≫ (BC.map T.pinning.θ.asIso.hom).hom.hom) = _
  rw [hiso, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, map_mul, map_mul, map_inv,
    affineBaseChangeEquiv_constantPoint]

/-- The correction lies in the unramified integral subgroup of the ambient model. -/
theorem correction_mem : correction T ∈ unramifiedUnit T.ambient :=
  Subgroup.mem_map_of_mem _ T.pinning.t_integral

/-- The Galois discrepancy of the correction is central in the geometric points. -/
theorem correction_central (σ : Ω ≃ₐ[F] Ω) :
    correction T * (σ • correction T)⁻¹ ∈ Subgroup.center (G.affinePoints 𝔸) := by
  let s : G.affinePoints 𝔸 →* G.affinePoints 𝔸 := MulDistribMulAction.toMonoidHom _ σ
  have h := central_of_conj s (G.affinePointsTarget T.pinning.θ.asIso.hom 𝔸)
    (G.affinePointsTarget T.δ.hom 𝔸) (fun y => ⟨σ⁻¹ • y, smul_inv_smul σ y⟩)
    (target_surjective T.pinning.θ.asIso) (correction T) (pinned_action T)
    (fun y => (target_smul _ σ y).symm) (fun y => (target_smul _ σ y).symm)
  have h' := Subgroup.inv_mem _ h
  rwa [mul_inv_rev, inv_inv] at h'

/-- The order bound transported to geometric points. -/
theorem correction_pow {b : ℕ} (hb : ChartOrderBound T b) (σ : Ω ≃ₐ[F] Ω) :
    (correction T * (σ • correction T)⁻¹) ^ b = 1 := by
  have h := congrArg (geometric G) (hb.2.2.2 (σ.restrictNormal L₀))
  rw [map_pow, map_mul, map_inv, map_one, ← smul_geometric] at h
  rw [← inv_inv (correction T * _), mul_inv_rev, inv_inv, inv_pow, h, inv_one]

end Model

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : D.G ⟶ G}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "L₀" => inertiaFixedField F
local notation "𝔦" => affinePointsTarget D.T.toGrp D.t (CommAlgCat.of F (SeparableClosure F))

/-- The geometric point of the reference torus given by the pinning correction. -/
abbrev torusPoint (T : TwistedLeviModel B U m)
    (e : (CommGroupScheme.baseChange (baseMap F L₀)).obj D.T ≅ T.pinning.pin.torus) :
    affinePoints D.T.toGrp 𝔸 :=
  geometric D.T.toGrp (rationalPoints.map (CommGroupScheme.groupHom e.inv) T.pinning.t)

/-- The reference torus point maps to the correction in the ambient group. -/
theorem torusPoint_map (T : TwistedLeviModel B U m)
    (e : (CommGroupScheme.baseChange (baseMap F L₀)).obj D.T ≅ T.pinning.pin.torus)
    (he : CommGroupScheme.groupHom e.hom ≫ T.pinning.inLevi =
      (GroupScheme.baseChange (baseMap F L₀)).map D.t) :
    D.G.affinePointsTarget m 𝔸 (𝔦 (torusPoint T e)) = correction T := by
  have h1 : (T.pinning.t ≫ (CommGroupScheme.groupHom e.inv).hom.hom) ≫
      (CommGroupScheme.groupHom e.hom).hom.hom = T.pinning.t := by
    rw [← comp_groupHom_comp, e.inv_hom_id]
    rfl
  unfold torusPoint correction
  refine (congrArg (D.G.affinePointsTarget m 𝔸) (geometric_map D.t _).symm).trans ?_
  refine (geometric_map m _).symm.trans ?_
  congr 1
  change ((T.pinning.t ≫ (CommGroupScheme.groupHom e.inv).hom.hom) ≫
      ((GroupScheme.baseChange (baseMap F L₀)).map D.t).hom.hom) ≫
      ((GroupScheme.baseChange (baseMap F L₀)).map m).hom.hom =
    T.pinning.t ≫ T.pinning.pin.inclusion.hom.hom
  rw [← he, ← T.pinning.inclusion]
  simp only [Grp.comp_hom_hom, Category.assoc]
  rw [reassoc_of% h1]

/-- Inertia fixes the reference torus point. -/
theorem torusPoint_inertia (T : TwistedLeviModel B U m)
    (e : (CommGroupScheme.baseChange (baseMap F L₀)).obj D.T ≅ T.pinning.pin.torus)
    (τ : separableInertia F) : τ.val • torusPoint T e = torusPoint T e :=
  inertia_smul_geometric _ τ _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The rational points of a connected reductive group are the Galois fixed geometric points. -/
theorem rationalMap_range {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) :
    (twistRationalMap F H).range =
      TwistedConjugacy.fixedGroup (Ω ≃ₐ[F] Ω) (H.affinePoints 𝔸) := by
  have : IsAffineHom H.X.hom := hH.isAffineHom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  ext g
  refine Iff.trans ?_ (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) H g)
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rationalCoeffEquiv F H x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (rationalCoeffEquiv F H).surjective x
    exact ⟨y, rfl⟩

/-- The statement with its local definitions unfolded. -/
theorem origin_exists (T : TwistedLeviModel B U m) (hcor : IsCorootCorrection T)
    (hM : D.M = T.levi) (hcenter : D.MapsCenter m)
    (hθ : m ≫ T.pinning.θ.asIso.hom = D.θ.asIso.hom ≫ m)
    (e : (CommGroupScheme.baseChange (baseMap F L₀)).obj D.T ≅ T.pinning.pin.torus)
    (he : CommGroupScheme.groupHom e.hom ≫ T.pinning.inLevi =
      (GroupScheme.baseChange (baseMap F L₀)).map D.t)
    {Y : Type w} (C : TwistedSpace (D.G.affinePoints 𝔸) Y) (o : Y)
    (ho : (C.ad o).toMonoidHom = D.G.affinePointsTarget T.δM.hom 𝔸) :
    ∃ t ∈ unramifiedUnit D.Q, D.G.affinePointsTarget m 𝔸 (𝔦 t) = correction T ∧
      ∃ (Z : DiagramCentralCocycle D) (O : DiagramOrigin Z C),
        (∀ σ : Ω ≃ₐ[F] Ω, Z.z.val σ = t * (σ • t)⁻¹) ∧
        O.δ = C.left (𝔦 t) o ∧ O.x = (𝔦 t)⁻¹ ∧ O.originAut.asIso = T.δM ∧
        (∀ y, Z.Rational ((C.chart O.δ).symm y) ↔
          y ∈ twistedCoset C (twistRationalMap F D.G).range o) ∧
        ∀ a : rationalPoints D.G,
          (B.left (rationalPoints.map m a) U.origin ∈ twistedCoset B U.K U.origin ↔
            (C.chart O.δ).symm (C.left (twistRationalMap F D.G a) o) ∈ unramifiedUnit D.M) := by
  have hm : Mono m.hom.hom := T.mono_hom
  have hmt : Mono D.t.hom.hom := D.maxT.2.1.mono_overHom
  obtain ⟨b, hb⟩ : ∃ b, ChartOrderBound T b := ⟨_, corootCorrection T hcor⟩
  obtain ⟨t, hK, hτ⟩ : ∃ t : affinePoints D.T.toGrp 𝔸,
      D.G.affinePointsTarget m 𝔸 (𝔦 t) = correction T ∧
        ∀ τ : separableInertia F, τ.val • t = t :=
    ⟨torusPoint T e, torusPoint_map T e he, torusPoint_inertia T e⟩
  have hsmul : ∀ (σ : Ω ≃ₐ[F] Ω) x, 𝔦 (σ • x) = σ • 𝔦 x := fun σ x => target_smul D.t σ x
  have hz : ∀ σ : Ω ≃ₐ[F] Ω, D.G.affinePointsTarget m 𝔸 (𝔦 (t * (σ • t)⁻¹)) =
      correction T * (σ • correction T)⁻¹ := fun σ => by
    rw [map_mul, map_inv, hsmul, map_mul, map_inv, target_smul, hK]
  have hcen : ∀ σ : Ω ≃ₐ[F] Ω, 𝔦 (t * (σ • t)⁻¹) ∈ Subgroup.center (D.G.affinePoints 𝔸) := by
    intro σ
    refine Subgroup.mem_center_iff.mpr fun y => target_injective m ?_
    rw [map_mul (D.G.affinePointsTarget m 𝔸) y, map_mul (D.G.affinePointsTarget m 𝔸) _ y, hz]
    exact Subgroup.mem_center_iff.mp (correction_central T σ) _
  have hpow : ∀ σ : Ω ≃ₐ[F] Ω, (t * (σ • t)⁻¹) ^ b = 1 := by
    intro σ
    refine target_injective D.t (target_injective m ?_)
    rw [map_pow, map_pow, hz, correction_pow T hb σ, map_one, map_one]
  have hcont : IsLocallyConstant fun σ : Ω ≃ₐ[F] Ω => t * (σ • t)⁻¹ := by
    have : IsAffineHom D.G.X.hom := D.redG.isAffineHom
    have : Smooth D.G.X.hom := D.redG.smooth
    have heq : (fun σ : Ω ≃ₐ[F] Ω => t * (σ • t)⁻¹) =
        (fun y => t * (Function.invFun 𝔦 y)⁻¹) ∘ fun σ : Ω ≃ₐ[F] Ω => σ • 𝔦 t := by
      funext σ
      rw [Function.comp_apply, ← hsmul, Function.leftInverse_invFun (target_injective D.t)]
    rw [heq]
    exact (LocalDuality.InnerFormGalois.isLocallyConstant_smul (𝔦 t)).comp _
  let z : TwistedConjugacy.Cocycle (Ω ≃ₐ[F] Ω) (affinePoints D.T.toGrp 𝔸) :=
    ⟨fun σ => t * (σ • t)⁻¹, fun σ τ => by
      show t * ((σ * τ) • t)⁻¹ = t * (σ • t)⁻¹ * σ • (t * (τ • t)⁻¹)
      rw [smul_mul', smul_inv', mul_smul]
      group⟩
  have hzv : ∀ σ, z.val σ = t * (σ • t)⁻¹ := fun σ => rfl
  let Z : DiagramCentralCocycle D :=
    { z := z
      continuous := hcont
      unramified := fun τ => by
        rw [hzv, hτ, mul_inv_cancel]
      tame := fun σ => ⟨b, hb.2.1, hb.2.2.1, hpow σ⟩
      center := fun σ => by
        rw [hzv]
        exact hcen σ
      centerH := fun σ => by
        rw [hzv]
        refine hcenter _ ?_
        rw [target_comp, hz]
        exact correction_central T σ }
  have hit : 𝔦 t ∈ unramifiedUnit D.M := by
    have hinc : IsClosedSubgroup T.inclusion.hom := by
      rw [← T.factor]
      exact T.isLevi.isClosedSubgroup.comp (relativeParabolicClosed _ _ _ _ T.redG T.parabolic)
    rw [hM, unramifiedUnit_eq_comap T.ambient T.levi T.inclusion hinc, Subgroup.mem_comap, hK]
    exact correction_mem T
  have ho' : ∀ y, C.ad o y = D.G.affinePointsTarget T.δM.hom 𝔸 y := fun y =>
    DFunLike.congr_fun ho y
  let O : DiagramOrigin Z C :=
    { δ := C.left (𝔦 t) o
      action := by
        refine MonoidHom.ext fun x => target_injective m ?_
        rw [MulEquiv.coe_toMonoidHom, TwistedSpace.ad_left, MulEquiv.trans_apply,
          MulAut.conj_apply, ho', map_mul, map_mul, map_inv, hK, target_comm T.preserves.symm,
          target_comm hθ.symm, pinned_action]
      tame := by
        refine ⟨orderOf T.pinning.θ, T.pinning.finite.orderOf_pos, hb.1, ?_⟩
        have h := CentralizerModelReduction.aut_pow_comm m D.θ T.pinning.θ hθ
          (orderOf T.pinning.θ)
        rw [pow_orderOf_eq_one] at h
        refine Aut.ext (Iso.ext (eq_of_comp_eq_of_mono m ?_))
        rw [← h]
        exact (Category.comp_id m).trans (Category.id_comp m).symm
      x := (𝔦 t)⁻¹
      unit := Subgroup.inv_mem _ hit
      rational := fun σ => by
        change σ • (𝔦 t)⁻¹ = 𝔦 (z.val σ) * (𝔦 t)⁻¹
        rw [hzv, ← Subgroup.mem_center_iff.mp (hcen σ) (𝔦 t)⁻¹, map_mul, map_inv, hsmul,
          smul_inv', inv_mul_cancel_left]
      originAut := Aut.of T.δM
      originAction := by
        rw [← C.mul_left, inv_mul_cancel, C.one_left]
        exact ho
      integral := by
        rw [hM]
        exact ⟨⟨T.actM.iso.hom, T.actM.generic_comm⟩, inferInstance⟩ }
  have hr := rationalMap_range D.redG
  refine ⟨t, ?_, hK, Z, O, hzv, rfl, rfl, rfl, ?_, ?_⟩
  · rw [D.modelT.2.2.2, Subgroup.mem_comap]
    exact hit
  · intro y
    obtain ⟨w, rfl⟩ := (C.chart (C.left (𝔦 t) o)).surjective y
    change Z.Rational ((C.chart (C.left (𝔦 t) o)).symm (C.chart (C.left (𝔦 t) o) w)) ↔
      C.left w (C.left (𝔦 t) o) ∈ twistedCoset C (twistRationalMap F D.G).range o
    rw [Equiv.symm_apply_apply, ← C.mul_left]
    constructor
    · intro hw
      refine ⟨w * 𝔦 t, ?_, rfl⟩
      rw [SetLike.mem_coe, hr]
      show ∀ σ : Ω ≃ₐ[F] Ω, σ • (w * 𝔦 t) = w * 𝔦 t
      intro σ
      have hw' : σ • w = 𝔦 (t * (σ • t)⁻¹) * w := hw σ
      rw [smul_mul', hw', ← Subgroup.mem_center_iff.mp (hcen σ) w, map_mul, map_inv, hsmul]
      group
    · rintro ⟨h, hh, heq⟩
      obtain rfl := (C.left_bijective o).1 heq
      rw [SetLike.mem_coe, hr] at hh
      have hh' : ∀ σ : Ω ≃ₐ[F] Ω, σ • (w * 𝔦 t) = w * 𝔦 t := hh
      intro σ
      have h1 : σ • w * σ • 𝔦 t = w * 𝔦 t := by
        rw [← smul_mul']
        exact hh' σ
      have h2 : σ • w = w * 𝔦 t * (σ • 𝔦 t)⁻¹ := by
        rw [← h1]
        group
      change σ • w = 𝔦 (t * (σ • t)⁻¹) * w
      rw [h2, ← Subgroup.mem_center_iff.mp (hcen σ) w, map_mul, map_inv, hsmul]
      group
  · intro a
    obtain ⟨_, hl⟩ := unramifiedUnitLang F
    have hlang := (hl D.G D.redG D.M D.redM).1
    have e1 : B.left (rationalPoints.map m a) U.origin ∈ twistedCoset B U.K U.origin ↔
        rationalPoints.map m a ∈ U.K := by
      constructor
      · rintro ⟨h, hh, heq⟩
        rwa [(B.left_bijective U.origin).1 heq] at hh
      · intro h
        exact ⟨_, h, rfl⟩
    have e2 : (C.chart (C.left (𝔦 t) o)).symm (C.left (twistRationalMap F D.G a) o) =
        twistRationalMap F D.G a * (𝔦 t)⁻¹ := by
      rw [Equiv.symm_apply_eq]
      change C.left (twistRationalMap F D.G a) o =
        C.left (twistRationalMap F D.G a * (𝔦 t)⁻¹) (C.left (𝔦 t) o)
      rw [← C.mul_left, inv_mul_cancel_right]
    change _ ↔ (C.chart (C.left (𝔦 t) o)).symm (C.left (twistRationalMap F D.G a) o) ∈
      unramifiedUnit D.M
    rw [e1, e2, Subgroup.mul_mem_cancel_right _ (Subgroup.inv_mem _ hit)]
    change a ∈ U.K.comap (rationalPoints.map m) ↔
      a ∈ (unramifiedUnit D.M).comap (twistRationalMap F D.G)
    rw [T.levelM, ← hM]
    exact SetLike.ext_iff.mp hlang a

end Main

end DiagramPinnedOriginProof

open DiagramPinnedOriginProof in
/-- The geometric diagram origin determined by the integral twisted Levi pinning. -/
theorem diagramPinnedOrigin : DiagramPinnedOriginStatement.{u,v,w} := by
  intro F _ _ _ _ _ D G _ X B U m T hcor hM hcenter hθ L b he A i r t₀ Y C o ho
  obtain ⟨e, he⟩ := he
  exact origin_exists T hcor hM hcenter hθ e he C o ho

end Langlands.Endoscopy.Weighted
