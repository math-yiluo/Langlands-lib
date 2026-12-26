import Langlands.Stabilization.Elliptic.TwistedTorusTransferProof
import Langlands.GroupScheme.Rational.GaloisToralPointDescent
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Rational.TorusTransporterWeylCocycle
import Langlands.GroupScheme.Torus.GaloisCocharacterRealizationProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Rational.TripleParabolicDescent
import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport
import Langlands.Endoscopy.TransferFactor.TorusTransportWeyl
import Langlands.Stabilization.Elliptic.DualModel.Embeddings

/-! # Rationality of Galois-stable strongly regular classes

Kottwitz (1982), Theorem 4.1, for strongly regular points: the proof of
`StronglyRegularStableClassRationalStatement`. A Galois-stable strongly regular point is the
image of a rational point of a twisted form of its centralizer torus, and the twisted torus
transfer `twistedTorusTransfer` conjugates it to a rational point. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open _root_.CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StronglyRegularStableClassRationalProof

section General

/-- Transport along an automorphism `a` of the base takes the centralizer of a point to the
centralizer of the transported point. -/
theorem descentTransport_pointCentralizer {B S : Scheme} (b : S ⟶ B) (a : S ⟶ S)
    (ha : a ≫ b = b) (G : GroupScheme B) (y : Over.mk b ⟶ G.X) :
    SubgroupFunctor.descentTransport b a ha G
        (((GroupScheme.baseChange b).obj G).pointCentralizer
          ((baseChangeBasePointsEquiv b G).symm y)) =
      ((GroupScheme.baseChange b).obj G).pointCentralizer ((baseChangeBasePointsEquiv b G).symm
        ((Over.homMk a ha : Over.mk b ⟶ Over.mk b) ≫ y)) := by
  ext T x
  rw [SubgroupFunctor.mem_descentTransport_iff_descentPoint]
  simp only [mem_pointCentralizer_baseChange_iff, baseChangePointsEquiv_descentPoint]
  let e := (descentTestIso b a ha T).inv
  let r : (Over.map b).obj T ⟶ Over.mk b := Over.homMk T.hom (by simp)
  let q : Over.mk b ⟶ Over.mk b := Over.homMk a ha
  let c := baseChangePointsEquiv b G T x
  have hr : (Over.homMk (U := (Over.map b).obj ((Over.map a).obj T))
      (V := Over.mk b) ((Over.map a).obj T).hom (by simp)) = e ≫ r ≫ q := by
    apply Over.OverMorphism.ext
    change T.hom ≫ a = 𝟙 _ ≫ T.hom ≫ a
    rw [Category.id_comp]
  rw [hr]
  change Commute (e ≫ c) ((e ≫ r ≫ q) ≫ y) ↔ Commute c (r ≫ (q ≫ y))
  have hcomm : Commute (e ≫ c) (e ≫ r ≫ (q ≫ y)) ↔ Commute c (r ≫ (q ≫ y)) := by
    change (e ≫ c) * (e ≫ (r ≫ (q ≫ y))) = (e ≫ (r ≫ (q ≫ y))) * (e ≫ c) ↔ _
    rw [← MonObj.comp_mul, ← MonObj.comp_mul, cancel_epi]
    rfl
  simp only [Category.assoc] at hcomm ⊢
  exact hcomm

/-- Transport along an automorphism of the base fixes the range of a base-changed
homomorphism. -/
theorem descentTransport_range_baseChange {B S : Scheme} (b : S ⟶ B) (a : S ⟶ S)
    (ha : a ≫ b = b) {G H : GroupScheme B} (i : H ⟶ G) :
    SubgroupFunctor.descentTransport b a ha G
        (SubgroupFunctor.range ((GroupScheme.baseChange b).map i)) =
      SubgroupFunctor.range ((GroupScheme.baseChange b).map i) := by
  rw [SubgroupFunctor.descentTransport_range, descentBaseChangeIso_naturality, SubgroupFunctor.range_iso_comp]

/-- A point conjugating one point into another, when the two centralizers are the range of
the same monomorphism from a commutative group, normalizes that monomorphism. -/
theorem mem_normalizerPoints_of_conj {S : Scheme} {T : CommGroupScheme S} {G : GroupScheme S}
    (j : T.toGrp ⟶ G) [Mono j.hom.hom.left] (y y' g : Over.mk (𝟙 S) ⟶ G.X)
    (hy : SubgroupFunctor.range j = G.pointCentralizer y)
    (hy' : SubgroupFunctor.range j = G.pointCentralizer y') (hg : y' = g * y * g⁻¹) :
    g ∈ normalizerPoints j := by
  apply torusNormalizer_le_normalizerPoints j
  rw [mem_torusNormalizer]
  intro V a t
  have ha : a = toUnit V := toUnit_unique _ _
  subst ha
  have hty : t ≫ j.hom.hom ∈ (G.pointCentralizer y).carrier V := by
    rw [← hy]
    exact ⟨t, rfl⟩
  have hty' : t ≫ j.hom.hom ∈ (G.pointCentralizer y').carrier V := by
    rw [← hy']
    exact ⟨t, rfl⟩
  rw [mem_pointCentralizer] at hty hty'
  have hy'V : toUnit V ≫ y' = (toUnit V ≫ g) * (toUnit V ≫ y) * (toUnit V ≫ g)⁻¹ := by
    rw [hg, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]
  rw [hy'V] at hty'
  set u := toUnit V ≫ g
  set x := t ≫ j.hom.hom
  set z := toUnit V ≫ y
  constructor
  · have hmem : u * x * u⁻¹ ∈ (G.pointCentralizer y').carrier V := by
      rw [mem_pointCentralizer, hy'V]
      calc u * x * u⁻¹ * (u * z * u⁻¹) = u * (x * z) * u⁻¹ := by group
        _ = u * (z * x) * u⁻¹ := by rw [hty]
        _ = u * z * u⁻¹ * (u * x * u⁻¹) := by group
    rw [← hy'] at hmem
    obtain ⟨t', ht'⟩ := hmem
    exact ⟨t', ht'.symm⟩
  · have hmem : u⁻¹ * x * u ∈ (G.pointCentralizer y).carrier V := by
      rw [mem_pointCentralizer]
      calc u⁻¹ * x * u * z = u⁻¹ * (x * (u * z * u⁻¹)) * u := by group
        _ = u⁻¹ * ((u * z * u⁻¹) * x) * u := by rw [hty']
        _ = z * (u⁻¹ * x * u) := by group
    rw [← hy] at hmem
    obtain ⟨t', ht'⟩ := hmem
    exact ⟨t', ht'.symm⟩

/-- A point in the range of a homomorphism from a commutative group centralizes it. -/
theorem isNormalizingPoint_refl_of_range {S : Scheme} {T : CommGroupScheme S}
    {G : GroupScheme S} (j : T.toGrp ⟶ G) (t : Over.mk (𝟙 S) ⟶ T.toGrp.X) :
    IsNormalizingPoint j (t ≫ j.hom.hom) (Iso.refl T) := by
  rw [isNormalizingPoint_refl_iff, ← innerIso_hom_comp,
    FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm, Category.id_comp]

/-- The map `ν ↦ ν ≫ φ` on cocharacter lattices. -/
def postcomp {S : Scheme} {T U : CommGroupScheme S} (φ : T ⟶ U) :
    cocharacterLattice T →ₗ[ℤ] cocharacterLattice U :=
  (AddMonoidHom.mk' (fun ν => ν ≫ φ) (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)).toIntLinearMap

/-- The value of `postcomp`. -/
@[simp] theorem postcomp_apply {S : Scheme} {T U : CommGroupScheme S} (φ : T ⟶ U)
    (ν : cocharacterLattice T) : postcomp φ ν = ν ≫ φ := rfl

/-- The conjugate of the inverse of an isomorphism along an automorphism of the base is the
inverse of its conjugate. -/
theorem descentConj_symm {B S' : Scheme} (b : S' ⟶ B) (a : S' ⟶ S') (ha : a ≫ b = b)
    {T U : CommGroupScheme B}
    (f : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj U) :
    descentConj b a ha f.symm = (descentConj b a ha f).symm := by
  apply Iso.ext
  simp [descentConj]

/-- The point `f⁻¹(τ)` is fixed by transport along `a` when `a(f) = f ≫ w` and `g`
conjugates the point `j(τ)` to its transport through `w`. -/
theorem descentBasePoint_twistedPoint {B S' : Scheme} (b : S' ⟶ B) (a : S' ⟶ S')
    (ha : a ≫ b = b) {T U : CommGroupScheme B} {H : GroupScheme B} (j : T.toGrp ⟶ H)
    [Mono ((GroupScheme.baseChange b).map j).hom.hom]
    (f : (CommGroupScheme.baseChange b).obj U ≅ (CommGroupScheme.baseChange b).obj T)
    (τ : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj T.toGrp).X)
    (g : Over.mk (𝟙 S') ⟶ ((GroupScheme.baseChange b).obj H).X)
    (w : (CommGroupScheme.baseChange b).obj T ≅ (CommGroupScheme.baseChange b).obj T)
    (hw : IsNormalizingPoint (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map j) g w)
    (hg : descentBasePoint b a ha H (τ ≫ ((GroupScheme.baseChange b).map j).hom.hom) =
      g * (τ ≫ ((GroupScheme.baseChange b).map j).hom.hom) * g⁻¹)
    (hfw : descentConj b a ha f = f ≪≫ w) :
    descentBasePoint b a ha U.toGrp (τ ≫ (CommGroupScheme.groupHom f.inv).hom.hom) =
      τ ≫ (CommGroupScheme.groupHom f.inv).hom.hom := by
  rw [descentBasePoint_map] at hg
  have h2 : g * (τ ≫ ((GroupScheme.baseChange b).map j).hom.hom) * g⁻¹ =
      (τ ≫ (CommGroupScheme.groupHom w.hom).hom.hom) ≫
        ((GroupScheme.baseChange b).map j).hom.hom := by
    have h := congrArg (fun φ => τ ≫ φ.hom.hom) hw
    simp only [Grp.comp_hom_hom] at h
    rw [← Category.assoc, comp_innerIso_hom, constantPoint_self] at h
    rw [h, Category.assoc]
  rw [h2] at hg
  have h3 := (cancel_mono _).mp hg
  rw [descentBasePoint_comp, h3]
  have h4 : (descentBaseChangeIso b a ha T.toGrp).inv ≫
      (GroupScheme.baseChange a).map (CommGroupScheme.groupHom f.inv) ≫
      (descentBaseChangeIso b a ha U.toGrp).hom =
      CommGroupScheme.groupHom (w.inv ≫ f.inv) := by
    have h := groupHom_descentConj_hom b a ha f.symm
    rw [Iso.symm_hom] at h
    rw [← h, descentConj_symm, hfw]
    rfl
  rw [h4, Category.assoc, ← Grp.comp_hom_hom, ← Endoscopy.TransferFactor.groupHom_comp_groupHom, Iso.hom_inv_id_assoc]

end General

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

/-- The coefficient action of `σ` on points over the algebraic closure is precomposition with
`Spec σ`. -/
theorem rationalConjugate_eq_symm {G : GroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K) (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    GaloisPointComparison.rationalConjugate F K G σ y =
      (baseChangeBasePointsEquiv (algebraBaseMap F K) G).symm
        ((Over.homMk (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) :
          Over.mk (algebraBaseMap F K) ⟶ Over.mk (algebraBaseMap F K)) ≫
          baseChangeBasePointsEquiv (algebraBaseMap F K) G y) := by
  rw [rationalConjugate_eq_ringTestMap]
  rfl

/-- On points of `G` with values in the algebraic closure, the coefficient action is the
Galois action `affinePointMap`. -/
theorem baseChangeBasePointsEquiv_rationalConjugate {G : GroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K) (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    baseChangeBasePointsEquiv (algebraBaseMap F K) G
        (GaloisPointComparison.rationalConjugate F K G σ y) =
      G.affinePointMap (CommAlgCat.ofHom (σ : K →ₐ[F] K))
        (baseChangeBasePointsEquiv (algebraBaseMap F K) G y) := by
  rw [rationalConjugate_eq_ringTestMap, MulEquiv.apply_symm_apply, affinePointMap_apply,
    FiniteFieldTorsorPoint.ringTestMap_eq_algSpec_map]

/-- The coefficient action on points over the algebraic closure is Galois transport. -/
theorem rationalConjugate_eq_descentBasePoint {G : GroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K) (n : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) :
    GaloisPointComparison.rationalConjugate F K G σ n =
      descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ)
        G n := by
  apply (baseChangeBasePointsEquiv (algebraBaseMap F K) G).injective
  rw [baseChangeBasePointsEquiv_rationalConjugate, baseChangeBasePointsEquiv_descentBasePoint]

/-- The centralizer of a Galois conjugate of a point whose centralizer is the range of a
base-changed homomorphism is the same range. -/
theorem range_eq_pointCentralizer_rationalConjugate {G H : GroupScheme (Spec (CommRingCat.of F))}
    (i : H ⟶ G) (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hy : SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i) =
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer y)
    (σ : K ≃ₐ[F] K) :
    SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i) =
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
        (GaloisPointComparison.rationalConjugate F K G σ y) := by
  rw [rationalConjugate_eq_symm, ← descentTransport_pointCentralizer, MulEquiv.symm_apply_apply,
    ← hy, descentTransport_range_baseChange]

/-- A Galois-stable class: every Galois conjugate of the point is a conjugate of it. -/
theorem exists_conj_rationalConjugate {G : GroupScheme (Spec (CommRingCat.of F))}
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hst : IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F K) G y))
    (σ : K ≃ₐ[F] K) :
    ∃ g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G),
      GaloisPointComparison.rationalConjugate F K G σ y = g * y * g⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (hst σ)
  obtain ⟨g, hg⟩ : ∃ g, baseChangeBasePointsEquiv (algebraBaseMap F K) G g = c⁻¹ :=
    ⟨_, MulEquiv.apply_symm_apply _ _⟩
  refine ⟨g, ?_⟩
  apply (baseChangeBasePointsEquiv (algebraBaseMap F K) G).injective
  rw [baseChangeBasePointsEquiv_rationalConjugate, map_mul, map_mul, map_inv, hg, inv_inv]
  have h2 := congrArg (fun z => c⁻¹ * z * c) hc
  beta_reduce at h2
  refine Eq.trans ?_ h2
  group

/-- The Galois conjugate of the inverse of an isomorphism is the inverse of its Galois
conjugate. -/
theorem galoisConj_iso_symm (σ : K ≃ₐ[F] K) {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U) :
    GaloisConj.iso σ f.symm = (GaloisConj.iso σ f).symm := by
  apply Iso.ext
  simp [GaloisConj.iso, descentConj]

/-- The two descriptions of the Galois conjugate of an automorphism of a base-changed torus
agree. -/
theorem torusAutGaloisTransport_eq (σ : K ≃ₐ[F] K) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) :
    torusAutGaloisTransport F K σ f = GaloisConj.iso σ f := rfl

section Cocycle

variable {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

/-- If `n` and `m` conjugate `y` to the same element, then `m⁻¹ n` commutes with `y`. -/
theorem commute_inv_mul_of_conj_eq {M : Type*} [Group M] (y n m : M)
    (h : n * y * n⁻¹ = m * y * m⁻¹) : (m⁻¹ * n) * y = y * (m⁻¹ * n) := by
  calc (m⁻¹ * n) * y = m⁻¹ * (n * y * n⁻¹) * n := by group
    _ = m⁻¹ * (m * y * m⁻¹) * n := by rw [h]
    _ = y * (m⁻¹ * n) := by group

/-- The automorphisms of the torus through which the conjugators of a strongly regular point
to its Galois conjugates act form a cocycle. -/
theorem normalizing_cocycle
    [Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion).hom.hom.left]
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hy : SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) =
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer y)
    (g : (K ≃ₐ[F] K) → rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (w : (K ≃ₐ[F] K) → ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus))
    (hw : ∀ σ, IsNormalizingPoint
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) (g σ) (w σ))
    (hg : ∀ σ, GaloisPointComparison.rationalConjugate F K G σ y = g σ * y * (g σ)⁻¹)
    (σ τ : K ≃ₐ[F] K) :
    w (σ * τ) = w σ ≪≫ torusAutGaloisTransport F K σ (w τ) := by
  have hn := (IsNormalizingPoint.rationalConjugate F K a.inclusion σ (hw τ)).mul (hw σ)
  have hconj : (GaloisPointComparison.rationalConjugate F K G σ (g τ) * g σ) * y *
      (GaloisPointComparison.rationalConjugate F K G σ (g τ) * g σ)⁻¹ =
        g (σ * τ) * y * (g (σ * τ))⁻¹ := by
    rw [DualModelConstruction.conj_mul_conj, ← hg σ, ← map_inv, ← map_mul, ← map_mul, ← hg τ,
      ← GaloisPointComparison.rationalConjugate_mul, hg (σ * τ)]
  have hc := commute_inv_mul_of_conj_eq _ _ _ hconj
  have hmem : (g (σ * τ))⁻¹ * (GaloisPointComparison.rationalConjugate F K G σ (g τ) * g σ) ∈
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer y).carrier
        (Over.mk (𝟙 _)) := by
    rw [mem_pointCentralizer, toUnit_unique (toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K))))) (𝟙 _),
      Category.id_comp]
    exact hc
  rw [← hy] at hmem
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hmem
  have hc' := isNormalizingPoint_refl_of_range
    (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) t
  rw [ht] at hc'
  have hn' := (hw (σ * τ)).mul hc'
  rw [mul_inv_cancel_left] at hn'
  have h := IsNormalizingPoint.unique _ hn' hn
  rw [Iso.refl_trans] at h
  exact h

/-- The Galois action on the cocharacters of the torus, twisted by a cocycle of
automorphisms: `σ ⋆ ν = σ(ν) ≫ w_σ⁻¹`. -/
def twistedRepresentation
    (w : (K ≃ₐ[F] K) → ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus))
    (h1 : w 1 = Iso.refl _) (hmul : ∀ σ τ, w (σ * τ) = w σ ≪≫ GaloisConj.iso σ (w τ)) :
    Representation ℤ (K ≃ₐ[F] K)
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)) where
  toFun σ := (postcomp (w σ).inv).comp (cocharacterLattice.galoisRepresentation F K a.torus σ)
  map_one' := by
    apply LinearMap.ext
    intro ν
    simp [h1]
  map_mul' σ τ := by
    apply LinearMap.ext
    intro ν
    change cocharacterLattice.galoisRepresentation F K a.torus (σ * τ) ν ≫ (w (σ * τ)).inv =
      cocharacterLattice.galoisRepresentation F K a.torus σ
        (cocharacterLattice.galoisRepresentation F K a.torus τ ν ≫ (w τ).inv) ≫ (w σ).inv
    have h := GaloisConj.galoisRepresentation_comp σ (w τ).symm
      (cocharacterLattice.galoisRepresentation F K a.torus τ ν)
    rw [Iso.symm_hom] at h
    rw [h, galoisConj_iso_symm, hmul, map_mul, Module.End.mul_apply]
    simp only [Iso.trans_inv, Iso.symm_hom, Category.assoc]

/-- The value of the twisted action. -/
theorem twistedRepresentation_apply
    (w : (K ≃ₐ[F] K) → ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus))
    (h1 : w 1 = Iso.refl _) (hmul : ∀ σ τ, w (σ * τ) = w σ ≪≫ GaloisConj.iso σ (w τ))
    (σ : K ≃ₐ[F] K) (ν) :
    twistedRepresentation a w h1 hmul σ ν =
      cocharacterLattice.galoisRepresentation F K a.torus σ ν ≫ (w σ).inv := rfl

/-- A conjugator from a strongly regular point to itself acts trivially on its torus. -/
theorem normalizing_eq_refl_of_fixed
    [Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion).hom.hom.left]
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hy : SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) =
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer y)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (w : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (hw : IsNormalizingPoint
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) g w)
    (hg : y = g * y * g⁻¹) : w = Iso.refl _ := by
  have hc := commute_inv_mul_of_conj_eq y g 1 (by rw [← hg]; group)
  rw [inv_one, one_mul] at hc
  have hmem : g ∈ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer y).carrier
      (Over.mk (𝟙 _)) := by
    rw [mem_pointCentralizer, toUnit_unique (toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K))))) (𝟙 _),
      Category.id_comp]
    exact hc
  rw [← hy] at hmem
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hmem
  have hc' := isNormalizingPoint_refl_of_range
    (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) t
  rw [ht] at hc'
  exact IsNormalizingPoint.unique _ hw hc'

/-- The twisted Galois action has open kernel: it is trivial on the automorphisms fixing a
field of definition of the point and a splitting field of the torus. -/
theorem twistedRepresentation_ker_isOpen [CharZero F] (hG : IsConnectedReductive G)
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (w : (K ≃ₐ[F] K) → ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus))
    (h1 : w 1 = Iso.refl _) (hmul : ∀ σ τ, w (σ * τ) = w σ ≪≫ GaloisConj.iso σ (w τ))
    (hfix : ∀ σ, GaloisPointComparison.rationalConjugate F K G σ y = y → w σ = Iso.refl _) :
    IsOpen ((twistedRepresentation a w h1 hmul).asGroupHom.ker : Set (K ≃ₐ[F] K)) := by
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have hTK := isSplitTorus_baseChange_algebraicClosure a.torus a.isMaximal.1
  obtain ⟨L, hL, hLfix⟩ := torusLatticeGaloisContinuity F K a.torus hTK
  obtain ⟨E, hE, hEfix⟩ :=
    GaloisPointComparison.exists_finite_fixing_rationalPoints F K (G := G) (fun _ : Unit => y)
  have : FiniteDimensional F L := hL
  have : FiniteDimensional F E := hE
  apply Subgroup.isOpen_mono (H₁ := L.fixingSubgroup ⊓ E.fixingSubgroup)
  · intro σ hσ
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [Representation.asGroupHom_apply, Units.val_one]
    apply LinearMap.ext
    intro ν
    rw [twistedRepresentation_apply, hfix σ (hEfix σ hσ.2 ()),
      (hLfix σ (fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ.1 x hx)).2]
    simp
  · rw [Subgroup.coe_inf]
    exact (IntermediateField.fixingSubgroup_isOpen L).inter
      (IntermediateField.fixingSubgroup_isOpen E)

/-- The isomorphism `f` realizing the twisted lattice satisfies `σ(f) = f ≫ w_σ`. -/
theorem galoisConj_iso_eq_trans [CharZero F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (hS : IsTorus S.toGrp)
    (w : (K ≃ₐ[F] K) → ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus))
    (h1 : w 1 = Iso.refl _) (hmul : ∀ σ τ, w (σ * τ) = w σ ≪≫ GaloisConj.iso σ (w τ))
    (e : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus) ≃+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj S))
    (he : ∀ σ m, e (twistedRepresentation a w h1 hmul σ m) =
      cocharacterLattice.galoisRepresentation F K S σ (e m))
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (hf : ∀ m₀, m₀ ≫ f.hom = e.symm m₀) (σ : K ≃ₐ[F] K) :
    GaloisConj.iso σ f = f ≪≫ w σ := by
  apply Iso.ext
  apply (isSplitTorus_baseChange_algebraicClosure S hS).hom_ext_of_cocharacters_over_field
  intro m₀
  obtain ⟨m₁, rfl⟩ : ∃ m₁, cocharacterLattice.galoisRepresentation F K S σ m₁ = m₀ :=
    ⟨cocharacterLattice.galoisRepresentation F K S σ⁻¹ m₀, by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  rw [← GaloisConj.galoisRepresentation_comp, hf, Iso.trans_hom, ← Category.assoc, hf]
  have h2 : e.symm (cocharacterLattice.galoisRepresentation F K S σ m₁) =
      twistedRepresentation a w h1 hmul σ (e.symm m₁) := by
    apply e.injective
    rw [AddEquiv.apply_symm_apply, he, AddEquiv.apply_symm_apply]
  rw [h2, twistedRepresentation_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Cocycle

section Main

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The twisted torus of Kottwitz (1982), §2: a point `y` over the algebraic closure whose
centralizer is the base change of a rational maximal torus `T` and whose class is Galois
stable is the image of a rational point of a twisted form `S` of `T`, under an isomorphism
`f : S_{\bar F} ≅ T_{\bar F}` whose Galois conjugates differ from it by conjugations. -/
theorem exists_twistedTorus (hG : IsConnectedReductive G) (a : Choice F G)
    (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (hy : (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer y).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion))
    (hst : IsGaloisStableClass (baseChangeBasePointsEquiv (algebraBaseMap F K) G y)) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus S.toGrp)
      (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus),
      (∀ σ : K ≃ₐ[F] K, ∃ g, a.IsConjugationComparison K a g (f.symm ≪≫ GaloisConj.iso σ f)) ∧
      ∃ s : rationalPoints S.toGrp,
        rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
          (rationalPoints.map (CommGroupScheme.groupHom f.hom)
            (baseChangeSectionHom (algebraBaseMap F K) S.toGrp s)) = y := by
  obtain ⟨hmono, hrange⟩ := hy
  have := hmono
  choose g hg using exists_conj_rationalConjugate y hst
  have hnorm : ∀ σ, g σ ∈ normalizerPoints
      (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) := fun σ =>
    mem_normalizerPoints_of_conj (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      _ y _ (g σ) hrange (range_eq_pointCentralizer_rationalConjugate a.inclusion y hrange σ) (hg σ)
  choose w hw using hnorm
  have hmul : ∀ σ τ, w (σ * τ) = w σ ≪≫ GaloisConj.iso σ (w τ) := fun σ τ =>
    (normalizing_cocycle a y hrange g w hw hg σ τ).trans (by rw [torusAutGaloisTransport_eq])
  have hfix : ∀ σ, GaloisPointComparison.rationalConjugate F K G σ y = y → w σ = Iso.refl _ :=
    fun σ h => normalizing_eq_refl_of_fixed a y hrange (g σ) (w σ) (hw σ) (by rw [← hg σ, h])
  have h1 : w 1 = Iso.refl _ := hfix 1 (GaloisPointComparison.rationalConjugate_one F K G y)
  have hopen := twistedRepresentation_ker_isOpen a hG y w h1 hmul hfix
  have hTK := isSplitTorus_baseChange_algebraicClosure a.torus a.isMaximal.1
  obtain ⟨hfree, hfin⟩ := hTK.free_finite_cocharacterLattice
  obtain ⟨S, -, e, hS, he, -⟩ := torusGaloisCocharacterRealization F K _
    (twistedRepresentation a w h1 hmul) hopen a.torus a.isMaximal.1 0 (fun σ m => by simp)
  have hSK := isSplitTorus_baseChange_algebraicClosure S hS
  obtain ⟨f, hf⟩ := DualRealization.exists_iso_of_cocharacterEquiv hSK hTK e.symm
  have hfw : ∀ σ, GaloisConj.iso σ f = f ≪≫ w σ :=
    galoisConj_iso_eq_trans a hS w h1 hmul e he f hf
  refine ⟨S, hS, f, fun σ => ⟨g σ, ?_⟩, ?_⟩
  · have hc : f.symm ≪≫ GaloisConj.iso σ f = w σ := by
      rw [hfw]
      simp
    rw [hc]
    exact hw σ
  · obtain ⟨τ, hτ⟩ : ∃ τ, τ ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map
        a.inclusion).hom.hom = y := by
      have hmem : y ∈ (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).pointCentralizer
          y).carrier (Over.mk (𝟙 _)) := by
        rw [mem_pointCentralizer,
          toUnit_unique (toUnit (Over.mk (𝟙 (Spec (CommRingCat.of K))))) (𝟙 _), Category.id_comp]
      rw [← hrange] at hmem
      exact SubgroupFunctor.mem_range.mp hmem
    have hpfix : ∀ σ, GaloisPointComparison.rationalConjugate F K S.toGrp σ
        (τ ≫ (CommGroupScheme.groupHom f.inv).hom.hom) =
          τ ≫ (CommGroupScheme.groupHom f.inv).hom.hom := fun σ => by
      rw [rationalConjugate_eq_descentBasePoint]
      refine descentBasePoint_twistedPoint _ _ _ a.inclusion f τ (g σ) (w σ) (hw σ) ?_ (hfw σ)
      rw [hτ, ← rationalConjugate_eq_descentBasePoint, hg σ]
    obtain ⟨x, hx⟩ := TwistedTorusTransferProof.exists_extendSection_of_fixed
      (baseChangeBasePointsEquiv (algebraBaseMap F K) S.toGrp
        (τ ≫ (CommGroupScheme.groupHom f.inv).hom.hom))
      (fun σ => by rw [← baseChangeBasePointsEquiv_rationalConjugate, hpfix])
    refine ⟨x, ?_⟩
    have hxp : baseChangeSectionHom (algebraBaseMap F K) S.toGrp x =
        τ ≫ (CommGroupScheme.groupHom f.inv).hom.hom := by
      apply (baseChangeBasePointsEquiv (algebraBaseMap F K) S.toGrp).injective
      rw [baseChangeBasePointsEquiv_baseChangeSectionHom, hx]
    have hfinal : (τ ≫ (CommGroupScheme.groupHom f.inv).hom.hom) ≫
        (CommGroupScheme.groupHom f.hom).hom.hom = τ := by
      rw [Category.assoc, ← Grp.comp_hom_hom, ← Endoscopy.TransferFactor.groupHom_comp_groupHom, Iso.inv_hom_id,
        show CommGroupScheme.groupHom (𝟙 _) = 𝟙 _ from rfl, Grp.id_hom_hom]
      exact Category.comp_id _
    rw [hxp]
    change ((τ ≫ (CommGroupScheme.groupHom f.inv).hom.hom) ≫
      (CommGroupScheme.groupHom f.hom).hom.hom) ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion).hom.hom = y
    rw [hfinal, hτ]

end Main

end StronglyRegularStableClassRationalProof

open StronglyRegularStableClassRationalProof in
/-- Kottwitz (1982), Theorem 4.1, for strongly regular points: the proof of
`StronglyRegularStableClassRationalStatement`. -/
theorem stronglyRegularStableClassRational : StronglyRegularStableClassRationalStatement := by
  intro F _ _ G hqs hsc a y hy hst
  obtain ⟨S, hS, f, hf, s, hs⟩ := exists_twistedTorus hqs.isConnectedReductive a y hy hst
  obtain ⟨g, hg⟩ := twistedTorusTransfer hqs hsc a S hS f hf
  obtain ⟨γ₀, hγ₀⟩ := hg s
  rw [hs] at hγ₀
  exact ⟨γ₀, g, hγ₀⟩

end Langlands.Stabilization.Elliptic
