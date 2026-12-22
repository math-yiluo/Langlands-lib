import Langlands.Endoscopy.Rigid.TorusLevelEvaluation
import Langlands.Endoscopy.Rigid.TransgressionProof

/-! # Rigid cocycles from a section of `W → Γ`

For a continuous section `s` of `W → Γ` with `u`-valued `2`-cocycle `ξ_s`, an invariant
algebraic `φ : u → Z` and a locally constant `b : Γ → G` with `φ ∘ ξ_s = ∂b`, the function
`x · s(σ) ↦ φ(x) b(σ)` is a rigid cocycle (Kaletha 2016, proof of Lemma 3.3). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy Transgression

universe u v

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section SectionCocycle

variable (W : UExtension F K)

/-- A continuous section `s` of `W → Γ` together with its `u`-valued `2`-cocycle
`ξ_s(σ, τ) = s(σ) s(τ) s(στ)⁻¹`. -/
structure UExtension.SectionDatum where
  s : (K ≃ₐ[F] K) → W.carrier
  ξ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → U F K
  continuous_s : Continuous s
  proj_s : ∀ σ, W.proj (s σ) = σ
  incl_ξ : ∀ σ τ, W.incl (ξ σ τ) = s σ * s τ * (s (σ * τ))⁻¹

variable {W} (D : W.SectionDatum) {G : Type v} [CommGroup G] [MulDistribMulAction (K ≃ₐ[F] K) G]

/-- `b : Γ → G` splits `φ ∘ ξ_s`: `φ(ξ_s(σ, τ)) = σ(b(τ)) · b(στ)⁻¹ · b(σ)`. -/
def UExtension.SectionDatum.IsSplitting (φ : U F K →* G) (b : (K ≃ₐ[F] K) → G) : Prop :=
  ∀ σ τ, φ (D.ξ σ τ) = σ • b τ * (b (σ * τ))⁻¹ * b σ

/-- The function `x · s(σ) ↦ φ(x) b(σ)` on `W`. -/
def sectionCocycleFun (φ : U F K →* G) (b : (K ≃ₐ[F] K) → G) (w : W.carrier) : G :=
  φ (coord W D.proj_s w) * b (W.proj w)

theorem sectionCocycleFun_mul {φ : U F K →* G} (hφσ : ∀ (σ : K ≃ₐ[F] K) (x : U F K),
      φ (σ • x) = σ • φ x)
    {b : (K ≃ₐ[F] K) → G} (hb : D.IsSplitting φ b) (v w : W.carrier) :
    sectionCocycleFun D φ b (v * w) =
      sectionCocycleFun D φ b v * v • sectionCocycleFun D φ b w := by
  have hξb : ∀ σ τ, φ (D.ξ σ τ) * b (σ * τ) = b σ * σ • b τ := by
    intro σ τ
    rw [hb, mul_right_comm (σ • b τ * (b (σ * τ))⁻¹), inv_mul_cancel_right, mul_comm]
  change φ (coord W D.proj_s (v * w)) * b (W.proj (v * w)) =
    φ (coord W D.proj_s v) * b (W.proj v) *
      W.proj v • (φ (coord W D.proj_s w) * b (W.proj w))
  rw [coord_mul W D.proj_s D.incl_ξ, map_mul, map_mul, hφσ, map_mul, mul_assoc, hξb,
    smul_mul', mul_mul_mul_comm]

theorem coord_s (σ : K ≃ₐ[F] K) : coord W D.proj_s (D.s σ) = 1 := by
  apply W.injective_incl
  rw [incl_coord, D.proj_s, mul_inv_cancel, map_one]

theorem IsSplitting.apply_one {φ : U F K →* G} {b : (K ≃ₐ[F] K) → G} (hb : D.IsSplitting φ b) :
    φ (D.ξ 1 1) = b 1 := by
  rw [hb, one_smul, mul_one, inv_mul_cancel_right]

variable {Z : Subgroup G}

/-- The rigid cocycle `x · s(σ) ↦ φ(x) b(σ)` of a splitting `b` of `φ ∘ ξ_s`. -/
def sectionCocycle (φ : InvariantHom F K Z) (b : (K ≃ₐ[F] K) → G) (hlc : IsLocallyConstant b)
    (hb : D.IsSplitting φ.val b) : RigidCocycle W G Z :=
  ⟨⟨sectionCocycleFun D φ.val b, sectionCocycleFun_mul D φ.property.2.2 hb⟩,
    ((IsAlgebraicHom.isLocallyConstant φ.property.1).comp_continuous
      (continuous_coord W D.continuous_s D.proj_s)).mul (hlc.comp_continuous W.continuous_proj),
    φ.val, φ.property.1, φ.property.2.1, fun x => by
      change φ.val (coord W D.proj_s (W.incl x)) * b (W.proj (W.incl x)) = φ.val x
      rw [coord_incl W D.proj_s D.incl_ξ, W.proj_incl, map_mul, map_inv,
        IsSplitting.apply_one D hb, inv_mul_cancel_right]⟩

theorem sectionCocycle_apply (φ : InvariantHom F K Z) (b : (K ≃ₐ[F] K) → G)
    (hlc : IsLocallyConstant b) (hb : D.IsSplitting φ.val b) (w : W.carrier) :
    (sectionCocycle D φ b hlc hb).val.val w = φ.val (coord W D.proj_s w) * b (W.proj w) := rfl

theorem sectionCocycle_s (φ : InvariantHom F K Z) (b : (K ≃ₐ[F] K) → G)
    (hlc : IsLocallyConstant b) (hb : D.IsSplitting φ.val b) (σ : K ≃ₐ[F] K) :
    (sectionCocycle D φ b hlc hb).val.val (D.s σ) = b σ := by
  rw [sectionCocycle_apply, coord_s, map_one, one_mul, D.proj_s]

theorem restrictCocycle_sectionCocycle (φ : InvariantHom F K Z) (b : (K ≃ₐ[F] K) → G)
    (hlc : IsLocallyConstant b) (hb : D.IsSplitting φ.val b) :
    restrictCocycle W (sectionCocycle D φ b hlc hb) = φ.val := by
  refine MonoidHom.ext fun x => ?_
  rw [restrictCocycle_apply]
  change φ.val (coord W D.proj_s (W.incl x)) * b (W.proj (W.incl x)) = φ.val x
  rw [coord_incl W D.proj_s D.incl_ξ, W.proj_incl, map_mul, map_inv,
    IsSplitting.apply_one D hb, inv_mul_cancel_right]

/-- The class depends only on `φ` and `b`. -/
theorem sectionCocycle_congr {φ φ' : InvariantHom F K Z} {b b' : (K ≃ₐ[F] K) → G}
    (hφ : φ.val = φ'.val) (hbb : b = b') (hlc : IsLocallyConstant b)
    (hb : D.IsSplitting φ.val b) (hlc' : IsLocallyConstant b') (hb' : D.IsSplitting φ'.val b') :
    sectionCocycle D φ b hlc hb = sectionCocycle D φ' b' hlc' hb' := by
  have : φ = φ' := Subtype.ext hφ
  subst this hbb
  rfl

/-- Changing `b` by a coboundary `σ ↦ a⁻¹ b(σ) σ(a)` does not change the class. -/
theorem sectionCocycle_equiv_of_coboundary (φ : InvariantHom F K Z) {b b' : (K ≃ₐ[F] K) → G}
    (a : G) (hbb : ∀ σ, b' σ = a⁻¹ * b σ * σ • a) (hlc : IsLocallyConstant b)
    (hb : D.IsSplitting φ.val b) (hlc' : IsLocallyConstant b') (hb' : D.IsSplitting φ.val b') :
    RigidH1.mk W (sectionCocycle D φ b hlc hb) = RigidH1.mk W (sectionCocycle D φ b' hlc' hb') := by
  refine Quotient.sound ⟨a, fun w => ?_⟩
  change φ.val (coord W D.proj_s w) * b' (W.proj w) =
    a⁻¹ * (φ.val (coord W D.proj_s w) * b (W.proj w)) * W.proj w • a
  rw [hbb]
  ac_rfl

/-- The product of the classes of two such cocycles. -/
theorem sectionCocycle_mul (φ₁ φ₂ φ : InvariantHom F K Z) {b₁ b₂ b : (K ≃ₐ[F] K) → G}
    (hφ : φ.val = φ₁.val * φ₂.val) (hbb : b = b₁ * b₂)
    (hlc₁ : IsLocallyConstant b₁) (hb₁ : D.IsSplitting φ₁.val b₁)
    (hlc₂ : IsLocallyConstant b₂) (hb₂ : D.IsSplitting φ₂.val b₂)
    (hlc : IsLocallyConstant b) (hb : D.IsSplitting φ.val b) :
    RigidH1.mk W (sectionCocycle D φ b hlc hb) =
      RigidH1.mk W (sectionCocycle D φ₁ b₁ hlc₁ hb₁) *
        RigidH1.mk W (sectionCocycle D φ₂ b₂ hlc₂ hb₂) := by
  rw [RigidH1.mk_mul]
  refine congrArg (RigidH1.mk W) (Subtype.ext (Subtype.ext (funext fun w => ?_)))
  change φ.val (coord W D.proj_s w) * b (W.proj w) =
    φ₁.val (coord W D.proj_s w) * b₁ (W.proj w) * (φ₂.val (coord W D.proj_s w) * b₂ (W.proj w))
  rw [hφ, hbb, MonoidHom.mul_apply, Pi.mul_apply, mul_mul_mul_comm]

/-- Two splittings of the same `φ ∘ ξ_s` whose ratio is a coboundary give the same class. -/
theorem sectionCocycle_eq_of_ratio (φ : InvariantHom F K Z) {b b' : (K ≃ₐ[F] K) → G}
    (a : G) (hbb : ∀ σ, b' σ * (b σ)⁻¹ = a⁻¹ * σ • a) (hlc : IsLocallyConstant b)
    (hb : D.IsSplitting φ.val b) (hlc' : IsLocallyConstant b') (hb' : D.IsSplitting φ.val b') :
    RigidH1.mk W (sectionCocycle D φ b hlc hb) = RigidH1.mk W (sectionCocycle D φ b' hlc' hb') :=
  sectionCocycle_equiv_of_coboundary D φ a (fun σ => by
    have h := hbb σ
    rw [mul_inv_eq_iff_eq_mul] at h
    rw [h]
    ac_rfl) hlc hb hlc' hb'

/-- For `φ = 1` a splitting `b` is a Galois cocycle. -/
theorem IsSplitting.cocycle {φ : U F K →* G} (hφ : φ = 1) {b : (K ≃ₐ[F] K) → G}
    (hb : D.IsSplitting φ b) (σ τ : K ≃ₐ[F] K) : b (σ * τ) = b σ * σ • b τ := by
  have h := hb σ τ
  rw [hφ, MonoidHom.one_apply, mul_right_comm, eq_comm, mul_inv_eq_one] at h
  rw [← h, mul_comm]

/-- The inflation of a class with a given locally constant representative. -/
theorem inflation_eq_mk (x : StableOrbit.LocallyConstantH1 (K ≃ₐ[F] K) G)
    (c : Cocycle (K ≃ₐ[F] K) G) (hc : IsLocallyConstant c.val)
    (hx : Quotient.mk (cohomologySetoid _ _) c = x.val) :
    inflation (Z := Z) W x = RigidH1.mk W ⟨inflateCocycle W c, isRigidCocycle_inflateCocycle W c hc⟩ := by
  obtain ⟨a, ha⟩ := Quotient.exact ((Classical.choose_spec x.property).2.trans hx.symm)
  exact Quotient.sound ⟨a, fun e => ha (W.proj e)⟩

/-- For `φ = 1` the class is the inflation of the Galois cocycle `b`. -/
theorem sectionCocycle_eq_inflation (φ : InvariantHom F K Z) (hφ : φ.val = 1)
    {b : (K ≃ₐ[F] K) → G} (hlc : IsLocallyConstant b) (hb : D.IsSplitting φ.val b) :
    RigidH1.mk W (sectionCocycle D φ b hlc hb) =
      RigidH1.mk W ⟨inflateCocycle W ⟨b, IsSplitting.cocycle D hφ hb⟩,
        isRigidCocycle_inflateCocycle W _ hlc⟩ := by
  refine congrArg (RigidH1.mk W) (Subtype.ext (Subtype.ext (funext fun w => ?_)))
  change φ.val (coord W D.proj_s w) * b (W.proj w) = b (W.proj w)
  rw [hφ, MonoidHom.one_apply, one_mul]

/-- Naturality in the coefficients. -/
theorem map_sectionCocycle {G' : Type v} [CommGroup G'] [MulDistribMulAction (K ≃ₐ[F] K) G']
    {Z' : Subgroup G'} (f : G →* G') (hf : ∀ (σ : K ≃ₐ[F] K) (g : G), f (σ • g) = σ • f g)
    (hfZ : ∀ g ∈ Z, f g ∈ Z') (φ : InvariantHom F K Z) (φ' : InvariantHom F K Z')
    (hφ : φ'.val = f.comp φ.val) {b : (K ≃ₐ[F] K) → G} (hlc : IsLocallyConstant b)
    (hb : D.IsSplitting φ.val b) (hlc' : IsLocallyConstant fun σ => f (b σ))
    (hb' : D.IsSplitting φ'.val fun σ => f (b σ)) :
    RigidH1.map W f hf hfZ (RigidH1.mk W (sectionCocycle D φ b hlc hb)) =
      RigidH1.mk W (sectionCocycle D φ' (fun σ => f (b σ)) hlc' hb') := by
  change RigidH1.mk W (mapRigidCocycle W f hf hfZ _) = _
  refine congrArg (RigidH1.mk W) (Subtype.ext (Subtype.ext (funext fun w => ?_)))
  change f (φ.val (coord W D.proj_s w) * b (W.proj w)) =
    φ'.val (coord W D.proj_s w) * f (b (W.proj w))
  rw [hφ, map_mul, MonoidHom.comp_apply]

end SectionCocycle

section Torus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

variable {W : UExtension F K} (D : W.SectionDatum) {S : CommGroupScheme (Spec (CommRingCat.of F))}

/-- The constant map `Γ_{E/F} → Kˣ` with value `c`. -/
def levelConstMap (i : Level F K) (c : Kˣ) : LevelMaps i := fun _ => c

omit [IsGalois F K] in
theorem levelConstMap_apply (i : Level F K) (c : Kˣ) (b : i.Quot) : levelConstMap i c b = c :=
  rfl

theorem levelEval_levelConstMap {i : Level F K} {lam : Ylat F K S} (hsum : IsLevelNormZero i lam)
    (c : Kˣ) : levelEval i lam (levelConstMap i c) = 1 :=
  levelEval_const_eq_one hsum c

/-- `α : Γ → Maps(Γ_{E/F}, Kˣ)` splits the image of `ξ_s` at the level `(E/F, n)` modulo
constants: `σ(α(τ)) · α(στ)⁻¹ · α(σ)` is a representative in `R_{E/F}[n](K)` of
`ξ_s(σ, τ) ∈ u_{E/F,n}(K)`, up to a constant map. -/
def UExtension.SectionDatum.IsLevelSplitting (i : Level F K)
    (α : (K ≃ₐ[F] K) → LevelMaps i) : Prop :=
  ∀ σ τ, ∃ (f : levelR i) (c : Kˣ), (QuotientGroup.mk f : LevelU i) = levelProj i (D.ξ σ τ) ∧
    σ • α τ * (α (σ * τ))⁻¹ * α σ = f.val * levelConstMap i c

/-- Evaluating a level splitting at `λ` splits `levelHom λ ∘ ξ_s`. -/
theorem isSplitting_levelEval {i : Level F K} {lam : Ylat F K S} (hlam : IsLevelFixed i lam)
    (hsum : IsLevelNormZero i lam) {α : (K ≃ₐ[F] K) → LevelMaps i}
    (hα : D.IsLevelSplitting i α) :
    D.IsSplitting (levelHom i lam hsum) fun σ => levelEval i lam (α σ) := by
  intro σ τ
  obtain ⟨f, c, hf, he⟩ := hα σ τ
  rw [levelHom_apply, ← hf, levelEvalU_mk, smul_levelEval hlam, ← map_inv, ← map_mul, ← map_mul,
    he, map_mul, levelEval_levelConstMap hsum, mul_one]

/-- `levelHom λ` as an element of `Hom(u, Z)^Γ`. -/
def levelInvariantHom (i : Level F K) (lam : Ylat F K S) (hlam : IsLevelFixed i lam)
    (hsum : IsLevelNormZero i lam) (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) : InvariantHom F K Z :=
  ⟨levelHom i lam hsum, ⟨i, levelEvalU i lam hsum, rfl⟩, hZ,
    fun σ x => (smul_levelHom hlam hsum σ x).symm⟩

theorem levelInvariantHom_val (i : Level F K) (lam : Ylat F K S) (hlam : IsLevelFixed i lam)
    (hsum : IsLevelNormZero i lam) (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) :
    (levelInvariantHom i lam hlam hsum Z hZ).val = levelHom i lam hsum := rfl

/-- The rigid cocycle `x · s(σ) ↦ Ψ_λ(x) Ψ_λ(α(σ))` of a level splitting `α`. -/
def levelCocycle (i : Level F K) (lam : Ylat F K S) (hlam : IsLevelFixed i lam)
    (hsum : IsLevelNormZero i lam) (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) (α : (K ≃ₐ[F] K) → LevelMaps i)
    (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting i α) :
    RigidCocycle W (affinePoints S.toGrp (CommAlgCat.of F K)) Z :=
  sectionCocycle D (levelInvariantHom i lam hlam hsum Z hZ) (fun σ => levelEval i lam (α σ))
    (hlc.comp _) (isSplitting_levelEval D hlam hsum hα)

theorem levelCocycle_apply (i : Level F K) (lam : Ylat F K S) (hlam : IsLevelFixed i lam)
    (hsum : IsLevelNormZero i lam) (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) (α : (K ≃ₐ[F] K) → LevelMaps i)
    (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting i α) (w : W.carrier) :
    (levelCocycle D i lam hlam hsum Z hZ α hlc hα).val.val w =
      levelHom i lam hsum (coord W D.proj_s w) * levelEval i lam (α (W.proj w)) := rfl

theorem restrictCocycle_levelCocycle (i : Level F K) (lam : Ylat F K S)
    (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K)))
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) (α : (K ≃ₐ[F] K) → LevelMaps i)
    (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting i α) :
    restrictCocycle W (levelCocycle D i lam hlam hsum Z hZ α hlc hα) = levelHom i lam hsum :=
  restrictCocycle_sectionCocycle D _ _ _ _

/-- On `R_{E/F}[n](K)` the evaluation at `n μ` is trivial. -/
theorem levelEval_order_zsmul_eq_one (i : Level F K) (mu : Ylat F K S) (f : levelR i) :
    levelEval i ((i.order : ℤ) • mu) f.val = 1 := by
  rw [levelEval_apply]
  refine Finset.prod_eq_one fun b _ => ?_
  rw [map_zsmul, natCast_zsmul]
  exact cocharacterEval_eq_one_of_pow _ (f.property b)

/-- For `q(λ) = n ȳ` the homomorphism `levelHom λ` takes values in `Z(K) = ker q`. -/
theorem levelHom_mem_pointSubgroup (X : TorusObject F) (hX : X.IsValid K) (i : Level F K)
    {ybar : Ylat F K X.Sbar} {lam : Ylat F K X.S} (hsum : IsLevelNormZero i lam)
    (hq : latticeMap X.q lam = (i.order : ℤ) • ybar) (x : U F K) :
    levelHom i lam hsum x ∈ pointSubgroup K X.z := by
  refine (hX.ker _).mp ?_
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (levelProj i x)
  rw [levelHom_apply, ← hf, levelEvalU_mk, affinePointsTarget_levelEval, hq]
  exact levelEval_order_zsmul_eq_one i ybar f

variable {S' : CommGroupScheme (Spec (CommRingCat.of F))}

omit [IsGalois F K] in
theorem isLevelFixed_latticeMap (f : S ⟶ S') {i : Level F K} {lam : Ylat F K S}
    (hlam : IsLevelFixed i lam) : IsLevelFixed i (latticeMap f lam) := fun σ hσ => by
  rw [← latticeMap_torusAction, hlam σ hσ]

theorem isLevelNormZero_latticeMap (f : S ⟶ S') {i : Level F K} {lam : Ylat F K S}
    (hsum : IsLevelNormZero i lam) : IsLevelNormZero i (latticeMap f lam) := by
  unfold IsLevelNormZero at hsum ⊢
  simp only [← latticeMap_torusAction]
  rw [← map_sum, hsum, map_zero]

/-- Naturality of `levelHom` in the torus. -/
theorem affinePointsTarget_levelHom (f : S ⟶ S') (i : Level F K) {lam : Ylat F K S}
    (hsum : IsLevelNormZero i lam) (hsum' : IsLevelNormZero i (latticeMap f lam)) :
    (affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)).comp
      (levelHom i lam hsum) = levelHom i (latticeMap f lam) hsum' := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (levelProj i x)
  rw [MonoidHom.comp_apply, levelHom_apply, levelHom_apply, ← hg, levelEvalU_mk, levelEvalU_mk,
    affinePointsTarget_levelEval]

/-- Naturality of the class of `levelCocycle` in the torus: the image under `f : S → S'` is the
class of the cocycle attached to `f_*(λ)` and the same level splitting. -/
theorem map_levelCocycle (f : S ⟶ S') {Z : Subgroup (affinePoints S.toGrp (CommAlgCat.of F K))}
    {Z' : Subgroup (affinePoints S'.toGrp (CommAlgCat.of F K))}
    (hfZ : ∀ g ∈ Z, affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K) g ∈ Z')
    (i : Level F K) {lam : Ylat F K S} (hlam : IsLevelFixed i lam) (hsum : IsLevelNormZero i lam)
    (hZ : ∀ x, levelHom i lam hsum x ∈ Z) (hsum' : IsLevelNormZero i (latticeMap f lam))
    (hZ' : ∀ x, levelHom i (latticeMap f lam) hsum' x ∈ Z') {α : (K ≃ₐ[F] K) → LevelMaps i}
    (hlc : IsLocallyConstant α) (hα : D.IsLevelSplitting i α) :
    RigidH1.map W (affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K))
        (affinePointsTarget_smul (CommGroupScheme.groupHom f)) hfZ
        (RigidH1.mk W (levelCocycle D i lam hlam hsum Z hZ α hlc hα)) =
      RigidH1.mk W (levelCocycle D i (latticeMap f lam) (isLevelFixed_latticeMap f hlam) hsum' Z'
        hZ' α hlc hα) := by
  have hb : (fun σ => affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
      (levelEval i lam (α σ))) = fun σ => levelEval i (latticeMap f lam) (α σ) :=
    funext fun σ => affinePointsTarget_levelEval f i lam (α σ)
  have hlc' : IsLocallyConstant fun σ => affinePointsTarget S.toGrp (CommGroupScheme.groupHom f)
      (CommAlgCat.of F K) (levelEval i lam (α σ)) := (hlc.comp _).comp _
  have hb' := isSplitting_levelEval D (isLevelFixed_latticeMap f hlam) hsum' hα
  rw [← hb] at hb'
  refine (map_sectionCocycle D _ (affinePointsTarget_smul (CommGroupScheme.groupHom f)) hfZ
    (levelInvariantHom i lam hlam hsum Z hZ)
    (levelInvariantHom i (latticeMap f lam) (isLevelFixed_latticeMap f hlam) hsum' Z' hZ')
    (affinePointsTarget_levelHom f i hsum hsum').symm _ _ hlc' hb').trans ?_
  exact congrArg (RigidH1.mk W) (sectionCocycle_congr D rfl hb _ _ _ _)

end Torus

end Langlands.Endoscopy.Rigid
