import Langlands.Endoscopy.Cover.PinnedDualGroupConjugation
import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.Endoscopy.Cover.PinnedDualCentralizer
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Reductive.RootDatumCorootComparison
import Langlands.GroupScheme.Reductive.PinningLattice
import Langlands.GroupScheme.Torus.WeylImageFinite
import Langlands.GroupScheme.CorepresentedSmooth
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.AlgebraicGeometry.SmoothReducedProof

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.PinnedDualGroup

open LocalDuality TransferFactor Parameter Generic

universe u v w

section Conjugation

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base} {W : Type w} [Group W] {L : MatrixLGroup W}
  (D : PinnedDualGroup P b L)

/-- The rational point of `GL_n` over `ℂ` whose matrix is `g`. -/
def glPoint {n : ℕ} (g : ComplexGL n) :
    rationalPoints (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ)) :=
  (GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of ℂ) (Over.mk (𝟙 _))).symm
    (Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom g)

theorem map_pointsEquiv_glPoint {n : ℕ} (g : ComplexGL n) :
    Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
      (GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of ℂ) (Over.mk (𝟙 _)) (glPoint g)) = g := by
  rw [glPoint, MulEquiv.apply_symm_apply]
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _

/-- Rational points of `GL_n` over `ℂ` are determined by their matrices. -/
theorem glPoint_ext {n : ℕ}
    {z z' : rationalPoints (GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℂ))}
    (h : Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
        (GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of ℂ) (Over.mk (𝟙 _)) z) =
      Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom
        (GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of ℂ) (Over.mk (𝟙 _)) z')) :
    z = z' := by
  apply (GeneralLinear.pointsEquiv (Fin n) (CommRingCat.of ℂ) (Over.mk (𝟙 _))).injective
  apply Units.ext
  ext i j
  apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
  exact congrArg (fun m : GL (Fin n) ℂ => m i j) h

/-- The representation `D.rep` followed by conjugation by `g` in `GL_n`. -/
def conjRep (g : ComplexGL L.n) : MatrixRepresentation D.group (Fin L.n) :=
  D.rep ≫ ((GeneralLinear.groupScheme (Fin L.n) (CommRingCat.of ℂ)).innerIso (glPoint g)).hom

theorem conjRep_rationalMatrix (g : ComplexGL L.n) (x : rationalPoints D.group) :
    (D.conjRep g).rationalMatrix x = g * D.matrix x * g⁻¹ := by
  rw [MatrixRepresentation.rationalMatrix_apply, conjRep, Grp.comp_hom_hom, ← Category.assoc,
    GroupScheme.comp_innerIso_hom, GroupScheme.constantPoint_self, map_mul, map_mul, map_inv,
    map_mul, map_mul, map_inv, map_pointsEquiv_glPoint]
  rfl

/-- Conjugation by the `GL_n`-component of an element of `L.group` preserves `L.dual`. -/
theorem conj_mem_dual {g : ComplexGL L.n} {w : W} (hg : (g, w) ∈ L.group)
    {h : ComplexGL L.n} (hh : h ∈ L.dual) : g * h * g⁻¹ ∈ L.dual := by
  have hh' : ((h, 1) : ComplexGL L.n × W) ∈ L.group := hh
  have h1 : ((g, w) * (h, 1) * (g, w)⁻¹ : ComplexGL L.n × W) ∈ L.group :=
    L.group.mul_mem (L.group.mul_mem hg hh') (L.group.inv_mem hg)
  have h2 : ((g, w) * (h, 1) * (g, w)⁻¹ : ComplexGL L.n × W) = (g * h * g⁻¹, 1) := by
    ext <;> simp
  rw [h2] at h1
  exact h1

theorem conj_inv_mem_dual {g : ComplexGL L.n} {w : W} (hg : (g, w) ∈ L.group)
    {h : ComplexGL L.n} (hh : h ∈ L.dual) : g⁻¹ * h * g ∈ L.dual := by
  have := conj_mem_dual (L.group.inv_mem hg) hh
  simpa using this

/-- Conjugating `D.rep` by `g` does not change its image. -/
theorem range_conjRep {g : ComplexGL L.n} {w : W} (hg : (g, w) ∈ L.group) :
    SubgroupFunctor.range (D.conjRep g) = SubgroupFunctor.range D.rep := by
  have : Smooth D.group.X.hom := D.pinning.isConnectedReductive.smooth
  have : IsReduced D.group.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _
      D.group.X.hom
  have hdense :=
    Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed ℂ
      D.group.X
  have hc : IsClosedSubgroup (D.conjRep g) := D.isClosedSubgroup.comp_iso _
  have hmem : ∀ x : rationalPoints D.group, D.matrix x ∈ L.dual := fun x => by
    rw [D.dual_eq]
    exact ⟨x, rfl⟩
  apply le_antisymm
  · apply SubgroupFunctor.range_le_of_dense_rationalPoints hdense D.isClosedSubgroup
    rintro _ ⟨x, rfl⟩
    have h1 := conj_mem_dual hg (hmem x)
    rw [D.dual_eq] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, glPoint_ext ?_⟩
    change D.rep.rationalMatrix y = (D.conjRep g).rationalMatrix x
    rw [conjRep_rationalMatrix]
    exact hy
  · apply SubgroupFunctor.range_le_of_dense_rationalPoints hdense hc
    rintro _ ⟨x, rfl⟩
    have h1 := conj_inv_mem_dual hg (hmem x)
    rw [D.dual_eq] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, glPoint_ext ?_⟩
    change (D.conjRep g).rationalMatrix y = D.rep.rationalMatrix x
    rw [conjRep_rationalMatrix]
    change g * D.rep.rationalMatrix y * g⁻¹ = _
    rw [hy]
    change g * (g⁻¹ * D.matrix x * g) * g⁻¹ = D.matrix x
    group

/-- Conjugation by `g` is the matrix form of an automorphism of `D.group`. -/
theorem exists_conjIso {g : ComplexGL L.n} {w : W} (hg : (g, w) ∈ L.group) :
    ∃ θ : D.group ≅ D.group,
      θ.hom ≫ D.rep = D.conjRep g ∧
      ∀ x, D.matrix (rationalPoints.map θ.hom x) = g * D.matrix x * g⁻¹ := by
  have hc : IsClosedSubgroup (D.conjRep g) := D.isClosedSubgroup.comp_iso _
  obtain ⟨θ, hθ⟩ : ∃ θ : D.group ≅ D.group, θ.hom ≫ D.rep = D.conjRep g :=
    ⟨_, hc.sourceIsoOfRangeEq_hom_comp D.isClosedSubgroup (D.range_conjRep hg)⟩
  refine ⟨θ, hθ, fun x => ?_⟩
  rw [← D.conjRep_rationalMatrix g x, ← hθ]
  exact (MatrixRepresentation.rationalMatrix_restrict D.rep θ.hom x).symm

/-- The automorphism `y ↦ σ(ω⁻¹ y)` of the cocharacter lattice `Y` of `T_K`, for `σ` in the
Galois group and `ω` in the Weyl group of `P`. -/
def latAut (σ : K ≃ₐ[F] K) (ω : P.weylGroup) :
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) ≃+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) where
  toFun y := torusAction F K T σ ((ω⁻¹ : P.weylGroup).val.toHom.coweightMap y)
  invFun y := (ω⁻¹ : P.weylGroup).val.coweightEquiv.symm (torusAction F K T σ⁻¹ y)
  left_inv y := by
    change (ω⁻¹ : P.weylGroup).val.coweightEquiv.symm (torusAction F K T σ⁻¹
      (torusAction F K T σ ((ω⁻¹ : P.weylGroup).val.coweightEquiv y))) = y
    rw [Representation.inv_self_apply, LinearEquiv.symm_apply_apply]
  right_inv y := by
    change torusAction F K T σ ((ω⁻¹ : P.weylGroup).val.coweightEquiv
      ((ω⁻¹ : P.weylGroup).val.coweightEquiv.symm (torusAction F K T σ⁻¹ y))) = y
    rw [LinearEquiv.apply_symm_apply, Representation.self_inv_apply]
  map_add' y z := by
    simp only [map_add]

theorem latAut_apply (σ : K ≃ₐ[F] K) (ω : P.weylGroup)
    (y : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    latAut σ ω y = torusAction F K T σ ((ω⁻¹ : P.weylGroup).val.toHom.coweightMap y) :=
  rfl

/-- The automorphism `χ ↦ datum⁻¹(σ(ω⁻¹(datum χ)))` of the character lattice of `T̂`. -/
def charAut (σ : K ≃ₐ[F] K) (ω : P.weylGroup) :
    characterLattice D.pinning.torus ≃+ characterLattice D.pinning.torus :=
  D.datum.weightEquiv.toAddEquiv.trans ((latAut σ ω).trans D.datum.weightEquiv.symm.toAddEquiv)

theorem weightMap_charAut (σ : K ≃ₐ[F] K) (ω : P.weylGroup)
    (χ : characterLattice D.pinning.torus) :
    D.datum.weightMap (D.charAut σ ω χ) = latAut σ ω (D.datum.weightMap χ) :=
  D.datum.weightEquiv.apply_symm_apply (latAut σ ω (D.datum.weightEquiv χ))

/-- A complex point of `T̂` with the character values of `torusPoint t` is `torusPoint t`. -/
theorem torusPoint_eq_of_characterValues {s : rationalPoints D.pinning.torus.toGrp}
    {t : SplitDual F K T}
    (h : ∀ χ : characterLattice D.pinning.torus, characterValues s (Multiplicative.ofAdd χ) =
      ((t (Multiplicative.ofAdd (D.datum.weightMap χ)) : ℂˣ) : ℂ)) :
    s = D.torusPoint t := by
  obtain ⟨t', rfl⟩ := D.torusPoint_surjective s
  congr 1
  apply MonoidHom.ext
  intro y
  obtain ⟨χ, hχ⟩ := D.datum.bijective_weightMap.2 (Multiplicative.toAdd y)
  have hy : y = Multiplicative.ofAdd (D.datum.weightMap χ) := by
    rw [hχ, ofAdd_toAdd]
  rw [hy]
  exact Units.ext ((D.characterValues_torusPoint t' χ).symm.trans (h χ))

/-- Over `ℂ`, morphisms from a smooth scheme to a separated one are determined by their values
at complex points. -/
theorem overHom_ext_of_rationalPoints {X Y : Over (Spec (CommRingCat.of ℂ))} [Smooth X.hom]
    [IsSeparated Y.hom] {f f' : X ⟶ Y}
    (h : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X, p ≫ f = p ≫ f') : f = f' := by
  have : IsReduced X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ X.hom
  exact Langlands.AlgebraicGeometry.PointTopology.hom_ext_of_denseRationalPoints
    (Langlands.AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed ℂ
      X) h

/-- If `θ` acts on matrices as conjugation by `g`, and conjugation by `g` acts on `j(T̂)` through
`t ↦ t ∘ σ ∘ ω⁻¹`, then `θ` restricts on `T̂` to the torus automorphism `θT` whose action on
characters is the matching lattice automorphism. -/
theorem torus_square {g : ComplexGL L.n} {θ : D.group ≅ D.group}
    (hθ : ∀ x, D.matrix (rationalPoints.map θ.hom x) = g * D.matrix x * g⁻¹)
    (σ : K ≃ₐ[F] K) (ω : P.weylGroup)
    (hconj : ∀ t, g * D.torusEmbedding t * g⁻¹ = D.torusEmbedding (weylOnDual P ω⁻¹
      (t.comp (torusAction F K T σ).toAddMonoidHom.toMultiplicative)))
    {θT : D.pinning.torus ≅ D.pinning.torus}
    (hθT : ∀ χ, D.datum.weightMap ((characterLattice.congr θT).symm χ) =
      latAut σ ω (D.datum.weightMap χ)) :
    D.pinning.inclusion ≫ θ.hom = CommGroupScheme.groupHom θT.hom ≫ D.pinning.inclusion := by
  have : Smooth D.pinning.torus.toGrp.X.hom := D.pinning.isSplitTorus.smooth
  apply Grp.hom_ext
  apply overHom_ext_of_rationalPoints
  intro p
  obtain ⟨t, rfl⟩ := D.torusPoint_surjective p
  have h1 : rationalPoints.map (CommGroupScheme.groupHom θT.hom) (D.torusPoint t) =
      D.torusPoint (weylOnDual P ω⁻¹
        (t.comp (torusAction F K T σ).toAddMonoidHom.toMultiplicative)) := by
    apply D.torusPoint_eq_of_characterValues
    intro χ
    rw [characterValues_map_groupHom, D.characterValues_torusPoint]
    rw [show D.datum.weightMap (θT.hom ≫ χ) = latAut σ ω (D.datum.weightMap χ) from hθT χ]
    rfl
  apply D.matrix_injective
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  change D.matrix (rationalPoints.map θ.hom
      (rationalPoints.map D.pinning.inclusion (D.torusPoint t))) =
    D.matrix (rationalPoints.map D.pinning.inclusion
      (rationalPoints.map (CommGroupScheme.groupHom θT.hom) (D.torusPoint t)))
  rw [hθ, h1]
  exact hconj t

/-- The simple root homomorphism attached to `datum a` is the matrix form of `x_a`. -/
theorem rootEmbedding_indexEquiv (a : D.pinning.base.support) :
    D.rootEmbedding (D.datum.indexEquiv a) = D.matrix.comp (D.simpleRootPoint a) := by
  have key : ∀ (a' : D.pinning.rootIndex) (h : a' ∈ D.pinning.base.support), a' = a.1 →
      D.simpleRootPoint ⟨a', h⟩ = D.simpleRootPoint a := by
    rintro a' h rfl
    rfl
  have h : D.datum.indexEquiv.symm (D.datum.indexEquiv a) ∈ D.pinning.base.support := by
    rw [Equiv.symm_apply_apply]
    exact a.2
  rw [rootEmbedding, dif_pos h, key _ h (Equiv.symm_apply_apply _ _)]

section Separation

open Multiplicative

/-- Homomorphisms `Y → ℂ^×` separate the points of `Y` when `Y` is the right factor of a perfect
`ℤ`-pairing. -/
theorem eq_of_forall_unitsHom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (p : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) [p.IsPerfPair] {y₁ y₂ : Y}
    (h : ∀ t : Multiplicative Y →* ℂˣ, t (ofAdd y₁) = t (ofAdd y₂)) : y₁ = y₂ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, p x (y₁ - y₂) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact sub_ne_zero.mpr hne
      ((LinearMap.IsPerfPair.separatingRight (p := p) inferInstance) _ hall)
  have h1 := h ((zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)).comp
    (p x).toAddMonoidHom.toMultiplicative)
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    LinearMap.toAddMonoidHom_coe, zpowersHom_apply] at h1
  have h2 : (Units.mk0 (2 : ℂ) two_ne_zero) ^ (p x (y₁ - y₂)) = 1 := by
    rw [map_sub, zpow_sub, h1, mul_inv_cancel]
  have h3 := congrArg (fun v : ℂˣ => ‖(v : ℂ)‖) h2
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Units.val_one, norm_one,
    Complex.norm_ofNat] at h3
  exact hx ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h3)

end Separation

/-- If conjugation by `g` acts on `j(T̂)` through `t ↦ t ∘ σ ∘ ω⁻¹` and carries `x_i` to
`x_{i'}`, then `i^∨ = σ(ω⁻¹ i'^∨)`. -/
theorem coroot_eq_latAut {g : ComplexGL L.n} (σ : K ≃ₐ[F] K) (ω : P.weylGroup)
    (hconj : ∀ t, g * D.torusEmbedding t * g⁻¹ = D.torusEmbedding (weylOnDual P ω⁻¹
      (t.comp (torusAction F K T σ).toAddMonoidHom.toMultiplicative)))
    {i i' : I} (hi : i ∈ b.support) (hi' : i' ∈ b.support)
    (hroot : ∀ c, g * D.rootEmbedding i c * g⁻¹ = D.rootEmbedding i' c) :
    P.coroot i = latAut σ ω (P.coroot i') := by
  apply eq_of_forall_unitsHom P.toLinearMap
  intro t
  have h1 := (D.isDualRootHom hi).2 t (Multiplicative.ofAdd 1)
  have h2 := (D.isDualRootHom hi').2 (weylOnDual P ω⁻¹
    (t.comp (torusAction F K T σ).toAddMonoidHom.toMultiplicative)) (Multiplicative.ofAdd 1)
  have h3 : (g * D.torusEmbedding t * g⁻¹) * (g * D.rootEmbedding i (Multiplicative.ofAdd 1) * g⁻¹) *
      (g * D.torusEmbedding t * g⁻¹)⁻¹ =
      g * (D.torusEmbedding t * D.rootEmbedding i (Multiplicative.ofAdd 1) *
        (D.torusEmbedding t)⁻¹) * g⁻¹ := by
    group
  rw [hconj t, hroot, h2, h1, hroot] at h3
  have h4 := Multiplicative.ofAdd.injective (D.rootEmbedding_injective hi' h3)
  simp only [toAdd_ofAdd, mul_one] at h4
  exact (Units.ext h4).symm

/-- The root `a'` matched with `a` by the torus automorphism `θT` is indexed by `i'` when
`(datum a)^∨ = σ(ω⁻¹ i'^∨)`. -/
theorem indexEquiv_eq_of_coroot {σ : K ≃ₐ[F] K} {ω : P.weylGroup}
    {θT : D.pinning.torus ≅ D.pinning.torus}
    (hθT : ∀ χ, D.datum.weightMap ((characterLattice.congr θT).symm χ) =
      latAut σ ω (D.datum.weightMap χ))
    {a a' : D.pinning.rootIndex}
    (ha : D.pinning.rootDatum.root a' = characterLattice.congr θT (D.pinning.rootDatum.root a))
    {i' : I} (hcor : P.coroot (D.datum.indexEquiv a) = latAut σ ω (P.coroot i')) :
    D.datum.indexEquiv a' = i' := by
  have hw : ∀ c, D.datum.weightMap (D.pinning.rootDatum.root c) =
      P.coroot (D.datum.indexEquiv c) := fun c => by
    have := congrFun D.datum.root_weightMap c
    simpa using this
  apply P.coroot.injective
  apply (latAut σ ω).injective
  rw [← hcor, ← hw, ← hw, ← hθT, ha, AddEquiv.symm_apply_apply]

/-- A permutation mapping a finite set into itself maps its complement into the complement. -/
theorem mem_iff_of_mapsTo {α : Type*} (s : Finset α) (σ : α ≃ α) (h : ∀ a ∈ s, σ a ∈ s)
    (a : α) : a ∈ s ↔ σ a ∈ s := by
  classical
  refine ⟨h a, fun ha => ?_⟩
  have himg : s.image σ = s := Finset.eq_of_subset_of_card_le
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact h y hy)
    (Finset.card_image_of_injective _ σ.injective).ge
  rw [← himg] at ha
  obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp ha
  rwa [← σ.injective hya]

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of ℂ) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of ℂ) 1

/-- If `θ` acts on matrices as conjugation by `g`, and conjugation by `g` carries `x_a` to
`x_{a'}`, then the differential of `θ` carries the pinned root vector `X_a` to `X_{a'}`. -/
theorem rootVector_of_conj {θ : D.group ≅ D.group} {g : ComplexGL L.n}
    (hθ : ∀ x, D.matrix (rationalPoints.map θ.hom x) = g * D.matrix x * g⁻¹)
    (a a' : D.pinning.base.support)
    (hx : ∀ c, g * D.matrix (D.simpleRootPoint a c) * g⁻¹ =
      D.matrix (D.simpleRootPoint a' c)) :
    Lie.targetMapLinear θ.hom (CommRingCat.of ℂ) (D.pinning.pinning.rootVector a) =
      D.pinning.pinning.rootVector a' := by
  have hcomp : (D.pinning.normalizedSimpleRootParametrizations a).hom ≫ θ.hom =
      (D.pinning.normalizedSimpleRootParametrizations a').hom := by
    have : Smooth (VectorGroup.groupScheme (CommRingCat.of ℂ) 1).X.hom :=
      Corepresented.smooth_groupScheme_iff.mpr inferInstance
    apply Grp.hom_ext
    apply overHom_ext_of_rationalPoints
    intro p
    obtain ⟨c, rfl⟩ : ∃ c : ℂ, p = VectorGroup.scalarPoint (CommRingCat.of ℂ)
        (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) := by
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((VectorGroup.coordinates (CommRingCat.of ℂ) 1 _ p).toAdd 0), ?_⟩
      rw [Iso.hom_inv_id_apply]
      apply VectorGroup.points_ext
      intro j
      rw [VectorGroup.coordinates_scalarPoint]
      exact congrArg (fun i => (VectorGroup.coordinates (CommRingCat.of ℂ) 1 _ p).toAdd i)
        (Subsingleton.elim j 0)
    apply D.matrix_injective
    rw [Grp.comp_hom_hom, ← Category.assoc]
    change D.matrix (rationalPoints.map θ.hom (D.simpleRootPoint a (Multiplicative.ofAdd c))) =
      D.matrix (D.simpleRootPoint a' (Multiplicative.ofAdd c))
    rw [hθ]
    exact hx _
  rw [← (D.pinning.normalizedSimpleRootParametrizations a).derivative,
    ← (D.pinning.normalizedSimpleRootParametrizations a').derivative, ← hcomp]
  rw [Lie.targetMapLinear_comp]
  rfl

end Conjugation

/-- **Pinned conjugation.** Conjugation by the `GL_n`-component `g` of `(g, w) ∈ L.group` that
preserves the splitting of a pinned dual group `D` is the matrix form of a pinned automorphism
of `D`, acting on `X^*(T̂) ≅ Y` through the Galois action of `w` up to a Weyl element. -/
theorem pinnedConjugation : PinnedConjugationStatement.{u, v, w} := by
  intro F K _ _ _ T I P b W _ _ q L D w g hg ⟨ω, hω⟩ hsimple
  obtain ⟨θG, -, hθG⟩ := D.exists_conjIso hg
  obtain ⟨θT, hθT⟩ : ∃ θT : D.pinning.torus ≅ D.pinning.torus, ∀ χ,
      D.datum.weightMap ((characterLattice.congr θT).symm χ) =
        latAut (q w)⁻¹ ω (D.datum.weightMap χ) := by
    refine ⟨D.pinning.isSplitTorus.isoOfCharacterEquiv D.pinning.isSplitTorus
      (D.charAut (q w)⁻¹ ω).symm, fun χ => ?_⟩
    rw [IsSplitTorus.character_congr_isoOfCharacterEquiv]
    exact D.weightMap_charAut _ ω χ
  have hsq := D.torus_square hθG (q w)⁻¹ ω hω hθT
  have hR := D.pinning.isRootDatum
  have hR' := hR.torusTransport θT θG hsq
  have : IsClosedImmersion D.pinning.inclusion.hom.hom.left := D.pinning.isMaximalTorus.2.1
  have : Smooth D.group.X.hom := D.pinning.isConnectedReductive.smooth
  have : Finite (weylImage D.pinning.inclusion) :=
    splitTorusWeylImageFinite ℂ D.group D.pinning.torus D.pinning.isSplitTorus
      D.pinning.inclusion D.pinning.isMaximalTorus.2.1
  let τ := hR'.rootIndexEquiv D.pinning.inclusion hR
  have hτroot : ∀ a, D.pinning.rootDatum.root (τ a) =
      characterLattice.congr θT (D.pinning.rootDatum.root a) :=
    fun a => hR'.rootIndexEquiv_root D.pinning.inclusion hR a
  have hτcoroot : ∀ a, D.pinning.rootDatum.coroot (τ a) =
      cocharacterLattice.congr θT (D.pinning.rootDatum.coroot a) :=
    fun a => hR'.rootIndexEquiv_coroot D.pinning.inclusion hR a
  have hfwd : ∀ a (ha : a ∈ D.pinning.base.support),
      ∃ ha' : τ a ∈ D.pinning.base.support, ∀ c,
        g * D.matrix (D.simpleRootPoint ⟨a, ha⟩ c) * g⁻¹ =
          D.matrix (D.simpleRootPoint ⟨τ a, ha'⟩ c) := by
    intro a ha
    have hi : D.datum.indexEquiv a ∈ b.support := (D.mem_base_iff a).mp ha
    obtain ⟨i', hi', hroot⟩ := hsimple _ hi
    have hcor := D.coroot_eq_latAut (q w)⁻¹ ω hω hi hi' hroot
    have hidx : D.datum.indexEquiv (τ a) = i' := D.indexEquiv_eq_of_coroot hθT (hτroot a) hcor
    have ha' : τ a ∈ D.pinning.base.support := by
      rw [D.mem_base_iff, hidx]
      exact hi'
    refine ⟨ha', fun c => ?_⟩
    have h1 := hroot c
    rw [← hidx, D.rootEmbedding_indexEquiv ⟨a, ha⟩, D.rootEmbedding_indexEquiv ⟨τ a, ha'⟩] at h1
    exact h1
  refine ⟨
    { torusIso := θT
      groupIso := θG
      square := hsq
      indexEquiv := τ
      root_eq := fun a => (hτroot a).symm
      coroot_eq := fun a => (hτcoroot a).symm
      simple_iff := mem_iff_of_mapsTo _ τ (fun a ha => (hfwd a ha).1)
      rootVector_eq := fun a => ?_ }, hθG, ω, fun χ => hθT χ⟩
  obtain ⟨a, ha⟩ := a
  obtain ⟨ha', hx⟩ := hfwd a ha
  exact D.rootVector_of_conj hθG ⟨a, ha⟩ ⟨τ a, ha'⟩ hx

end Langlands.Endoscopy.Cover.PinnedDualGroup
