import Langlands.AbelianScheme.SplitSemiabelianTateRankStatement
import Langlands.AbelianScheme.Tate.PrimeAdicFreeness
import Langlands.AbelianScheme.Tate.GeometricTorsionRankProof
import Langlands.AbelianScheme.Tate.TwistRankProof
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof
import Langlands.GroupScheme.Rational.FppfQuotientAction
import Langlands.GroupScheme.HomogeneousQuotientDimension
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective

/-! # Proof of the Tate rank of a semiabelian variety over an algebraically closed field -/

set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

namespace SplitSemiabelianTateRank

open GroupScheme GroupScheme.Tate

/-! ### Relative dimensions -/

/-- Near any point of its source, a smooth morphism is smooth of a fixed relative dimension on
an open subscheme: an affine chart on which the ring map is standard smooth. -/
theorem exists_open_smoothOfRelativeDimension {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    (x : X) : ∃ (d : ℕ) (W : X.Opens), x ∈ W ∧ SmoothOfRelativeDimension d (W.ι ≫ f) := by
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth f x
  let := (f.appLE U V e).hom.toAlgebra
  have hs' : Algebra.IsStandardSmooth Γ(Y, U) Γ(X, V) := hs
  obtain ⟨ιt, σ, hσ, hιt, ⟨Pr⟩⟩ := hs'.out
  have hd : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension Pr.dimension :=
    Pr.isStandardSmoothOfRelativeDimension rfl
  refine ⟨Pr.dimension, V, hx, ?_⟩
  have : IsAffine V := hV
  have : IsAffine U := hU
  have hres : SmoothOfRelativeDimension Pr.dimension (f.resLE U V e) := by
    rw [HasRingHomProperty.iff_of_isAffine (P := @SmoothOfRelativeDimension Pr.dimension)]
    have : (RingHom.toMorphismProperty
        (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension Pr.dimension))).RespectsIso :=
      RingHom.toMorphismProperty_respectsIso_iff.mp
        (HasRingHomProperty.isLocal_ringHomProperty
          (@SmoothOfRelativeDimension Pr.dimension)).respectsIso
    exact (MorphismProperty.arrow_mk_iso_iff (RingHom.toMorphismProperty
        (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension Pr.dimension)))
        (arrowResLEAppIso f U V e)).mpr
      (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ hd)
  rw [← Scheme.Hom.resLE_comp_ι f e]
  exact inferInstanceAs (SmoothOfRelativeDimension (Pr.dimension + 0) _)

/-- Smoothness of a given relative dimension transfers along isomorphisms over the base. -/
theorem smoothOfRelativeDimension_of_iso {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y)
    {d : ℕ} (h : SmoothOfRelativeDimension d Y.hom) : SmoothOfRelativeDimension d X.hom := by
  have hw : e.hom.left ≫ Y.hom = X.hom := Over.w e.hom
  rw [← hw]
  have : SmoothOfRelativeDimension d Y.hom := h
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).mapIso e).hom)
  have h0 := (inferInstance : SmoothOfRelativeDimension (0 + d) (e.hom.left ≫ Y.hom))
  rwa [zero_add] at h0

/-- Precomposing with an open immersion keeps the relative dimension. -/
theorem smoothOfRelativeDimension_ι_comp {X Y : Scheme.{u}} (f : X ⟶ Y) (W : X.Opens)
    {d : ℕ} (h : SmoothOfRelativeDimension d f) : SmoothOfRelativeDimension d (W.ι ≫ f) := by
  have : SmoothOfRelativeDimension d f := h
  have h0 := (inferInstance : SmoothOfRelativeDimension (0 + d) (W.ι ≫ f))
  rwa [zero_add] at h0

variable {k : Type u} [Field k]

/-- The split torus `𝔾_m^I` over a field is smooth of relative dimension `|I|`. -/
theorem smoothOfRelativeDimension_splitTorus (I : Type u) [Finite I] :
    SmoothOfRelativeDimension (Nat.card I) (splitTorus (Spec (CommRingCat.of k)) I).X.hom := by
  have hI := isSplitTorus_splitTorus (S := Spec (CommRingCat.of k)) I
  obtain ⟨r, hr⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    (splitTorus (Spec (CommRingCat.of k)) I).X.hom hI.smooth hI.connectedSpace
  have hrI : r = Nat.card I := by
    have := isAffineHom_splitTorus (Spec (CommRingCat.of k)) I
    rw [← Lie.dimension_eq_of_smoothOfRelativeDimension _ hr]
    exact splitTorus.finrank_lieKernel I k
  exact hrI ▸ hr

variable {G : CommGroupScheme (Spec (CommRingCat.of k))} (P : SplitSemiabelianPresentation G)

/-- The torus isomorphism of the presentation, read as an isomorphism of group objects from the
scheme-theoretic kernel of the quotient map to the split torus. -/
def kernelGrpIso : (CommGroupScheme.kernel P.quotientMap).toGrp ≅
    splitTorus (Spec (CommRingCat.of k)) (ULift.{u} (Fin P.torusRank)) where
  hom := CommGroupScheme.groupHom P.torusIso.inv
  inv := CommGroupScheme.groupHom P.torusIso.hom
  hom_inv_id := congrArg CommGroupScheme.groupHom P.torusIso.inv_hom_id
  inv_hom_id := congrArg CommGroupScheme.groupHom P.torusIso.hom_inv_id

/-- The kernel of the quotient map is smooth of relative dimension the torus rank. -/
theorem kernel_smoothOfRelativeDimension :
    SmoothOfRelativeDimension P.torusRank
      (GroupScheme.kernel (CommGroupScheme.groupHom P.quotientMap)).X.hom := by
  have h := smoothOfRelativeDimension_splitTorus (k := k) (ULift.{u} (Fin P.torusRank))
  rw [Nat.card_ulift, Nat.card_fin] at h
  exact smoothOfRelativeDimension_of_iso ((Grp.forget _).mapIso (kernelGrpIso P)) h

/-- SGA 7 I, IX (2.1.9)–(2.1.10) with zero unipotent rank: the dimension of `G` is the torus
rank plus the dimension of the abelian quotient. -/
theorem relativeDimension_eq (n : ℕ) (hn : SmoothOfRelativeDimension n G.X.hom) (α : ℕ)
    (hα : P.quotient.HasRelativeDimension α) : n = P.torusRank + α := by
  let q := CommGroupScheme.groupHom P.quotientMap
  have : Smooth q.hom.hom.left := P.smooth
  let ιK := (GroupScheme.kernelι q).hom.hom.left
  let eK : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (GroupScheme.kernel q).X := 1
  let y : (GroupScheme.kernel q).X.left := eK.left (IsLocalRing.closedPoint k)
  obtain ⟨d, W, hyW, hW⟩ := exists_open_smoothOfRelativeDimension q.hom.hom.left (ιK y)
  have hnd : n = d + α := by
    have : Nonempty W := ⟨⟨ιK y, hyW⟩⟩
    have h1 : SmoothOfRelativeDimension n (W.ι ≫ G.X.hom) :=
      smoothOfRelativeDimension_ι_comp _ W hn
    have h2 : SmoothOfRelativeDimension (d + α) (W.ι ≫ G.X.hom) := by
      have : SmoothOfRelativeDimension α P.quotient.X.hom := hα
      have : SmoothOfRelativeDimension d (W.ι ≫ q.hom.hom.left) := hW
      rw [← Over.w q.hom.hom, ← Category.assoc]
      infer_instance
    exact Langlands.GroupScheme.RelativeRoot.relativeDimension_eq (W.ι ≫ G.X.hom) h1 h2
  have hdμ : d = P.torusRank := by
    let W' := ιK ⁻¹ᵁ W
    have hpb := IsPullback.paste_vert (isPullback_morphismRestrict ιK W)
      (kernel_isPullback_scheme q)
    have h1 : SmoothOfRelativeDimension d (W'.ι ≫ (GroupScheme.kernel q).X.hom) :=
      MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d) hpb hW
    have h2 : SmoothOfRelativeDimension P.torusRank (W'.ι ≫ (GroupScheme.kernel q).X.hom) :=
      smoothOfRelativeDimension_ι_comp _ W' (kernel_smoothOfRelativeDimension P)
    have : Nonempty W' := ⟨⟨y, hyW⟩⟩
    exact Langlands.GroupScheme.RelativeRoot.relativeDimension_eq _ h1 h2
  omega

/-! ### Torsion points -/

/-- The base point `Spec k ⟶ Spec k`, at which the Tate modules are formed. -/
abbrev basePoint (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)

/-- The quotient map of the presentation, as a homomorphism of group objects. -/
abbrev quotientHom : G.toGrp ⟶ P.quotient.toGrp := CommGroupScheme.groupHom P.quotientMap

/-- If the points of a commutative group scheme at `T` are identified with families of units
of a ring `R`, then its `N`-torsion points at `T` are families of `N`-th roots of unity. -/
def levelPiEquiv {S : Scheme.{u}} {H : Grp (Over S)} [IsCommMonObj H.X] {T : Over S}
    {I : Type u} {R : Type u} [CommRing R] (φ : (T ⟶ H.X) ≃* (I → Rˣ)) (N : ℕ) :
    Level H T N ≃+ (I → TateTwist.Level R N) where
  toFun x i := Additive.ofMul ⟨φ (Additive.toMul x).val i, by
    rw [mem_rootsOfUnity, ← Pi.pow_apply, ← map_pow,
      (mem_levelGroup H T N _).mp (Additive.toMul x).property, map_one, Pi.one_apply]⟩
  invFun y := Additive.ofMul
    ⟨φ.symm (fun i => ((Additive.toMul (y i) : rootsOfUnity N R) : Rˣ)), by
      rw [mem_levelGroup, ← map_pow]
      convert map_one φ.symm
      funext i
      rw [Pi.pow_apply, Pi.one_apply]
      exact (mem_rootsOfUnity _ _).mp (Additive.toMul (y i)).property⟩
  left_inv x := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change φ.symm (fun i => φ (Additive.toMul x).val i) = (Additive.toMul x).val
    exact φ.symm_apply_apply _
  right_inv y := by
    funext i
    apply Additive.toMul.injective
    apply Subtype.ext
    change φ (φ.symm _) i = _
    rw [φ.apply_symm_apply]
  map_add' x y := by
    funext i
    apply Additive.toMul.injective
    apply Subtype.ext
    change φ ((Additive.toMul x).val * (Additive.toMul y).val) i =
      φ (Additive.toMul x).val i * φ (Additive.toMul y).val i
    rw [_root_.map_mul, Pi.mul_apply]

/-- A primitive `ℓ`-th root of unity in a separably closed field `Ω` in which `ℓ` is invertible
makes the `ℓ^m`-th roots of unity of `Ω` free of rank one over `ℤ/ℓ^m`. -/
def rankOneEquiv {Ω : Type u} [Field Ω] [IsSepClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Ω)]
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ ℓ) (m : ℕ) :
    ZMod (ℓ ^ m) ≃ₗ[ZMod (ℓ ^ m)] TateTwist.Level Ω (ℓ ^ m) :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (ZMod (ℓ ^ m)) _ (TateTwist.RankOne.generator hζ m))
    ⟨(injective_iff_map_eq_zero _).mpr fun _ ha =>
        TateTwist.RankOne.eq_zero_of_zmod_smul_generator hζ ha,
      fun x => TateTwist.RankOne.exists_zmod_smul_generator hζ m x⟩

/-- In a short exact sequence `0 → A → B → C → 0` of modules with `A ≅ R^a` and `C ≅ R^c`,
the middle term is isomorphic to `R^(a + c)`. -/
theorem nonempty_linearEquiv_of_exact {R : Type*} [CommRing R] {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]
    {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {a c : ℕ} (eA : (Fin a → R) ≃ₗ[R] A)
    (eC : (Fin c → R) ≃ₗ[R] C) : Nonempty ((Fin (a + c) → R) ≃ₗ[R] B) := by
  have : Module.Free R C := Module.Free.of_equiv eC
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g LinearMap.id hg
  let e := (hfg.splitSurjectiveEquiv hf ⟨l, hl⟩).1
  exact ⟨((LinearEquiv.funCongrLeft R R finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin a) (Fin c) R R)).trans
    ((eA.prodCongr eC).trans e.symm)⟩

/-- The `k`-points of the kernel of the quotient map are the families of units of `k` indexed
by the torus coordinates. -/
def kernelUnitsEquiv : (basePoint k ⟶ (GroupScheme.kernel (quotientHom P)).X) ≃*
    (ULift.{u} (Fin P.torusRank) → kˣ) :=
  (isoPointsEquiv (kernelGrpIso P) (basePoint k)).trans
    ((splitTorus.pointsEquiv (ULift.{u} (Fin P.torusRank)) (basePoint k)).trans
      (MulEquiv.piCongrRight fun _ => Units.mapEquiv
        (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv))

/-- The inclusion of the kernel is injective on torsion points. -/
theorem levelMap_kernelι_injective (N : ℕ) :
    Function.Injective (levelMap (basePoint k) (kernelι (quotientHom P)) N) := by
  intro x y h
  apply toSection_injective _ (basePoint k) N
  exact (cancel_mono (kernelι (quotientHom P)).hom.hom).mp
    (congrArg (fun z => (Additive.toMul z).val) h)

/-- Torsion points of `G` mapping to zero in the quotient come from the kernel. -/
theorem levelMap_exact (N : ℕ) :
    Function.Exact (levelMap (basePoint k) (kernelι (quotientHom P)) N)
      (levelMap (basePoint k) (quotientHom P) N) := by
  intro y
  constructor
  · intro hy
    have hs : (Additive.toMul y).val ≫ (quotientHom P).hom.hom = 1 :=
      congrArg (fun z => (Additive.toMul z).val) hy
    let t : basePoint k ⟶ (GroupScheme.kernel (quotientHom P)).X :=
      (kernelPointsEquiv (quotientHom P) (basePoint k)).symm ⟨_, hs⟩
    have ht : t ≫ (kernelι (quotientHom P)).hom.hom = (Additive.toMul y).val :=
      congrArg Subtype.val ((kernelPointsEquiv (quotientHom P) (basePoint k)).apply_symm_apply
        ⟨_, hs⟩)
    have hmem : t ∈ levelGroup (GroupScheme.kernel (quotientHom P)) (basePoint k) N := by
      rw [mem_levelGroup]
      apply (cancel_mono (kernelι (quotientHom P)).hom.hom).mp
      rw [MonObj.pow_comp, ht, MonObj.one_comp]
      exact (mem_levelGroup _ (basePoint k) N _).mp (Additive.toMul y).property
    refine ⟨Additive.ofMul ⟨t, hmem⟩, ?_⟩
    apply toSection_injective _ (basePoint k) N
    exact ht
  · rintro ⟨x, rfl⟩
    apply toSection_injective _ (basePoint k) N
    change ((Additive.toMul x).val ≫ (kernelι (quotientHom P)).hom.hom) ≫
      (quotientHom P).hom.hom = 1
    exact (kernelPointsEquiv (quotientHom P) (basePoint k) (Additive.toMul x).val).property

/-- The abelian quotient, smooth with connected underlying space, has a relative dimension. -/
theorem dimension_quotient_exists : ∃ α : ℕ, P.quotient.HasRelativeDimension α := by
  have : ConnectedSpace P.quotient.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := P.quotient.X.hom)
  exact Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _ P.quotient.X.hom
    inferInstance inferInstance

section AlgClosed

variable [IsAlgClosed k]

/-- The `k`-points of the kernel are `N`-divisible: `k` is algebraically closed. -/
theorem kernel_pow_surjective {N : ℕ} (hN : 0 < N)
    (t : basePoint k ⟶ (GroupScheme.kernel (quotientHom P)).X) : ∃ s, s ^ N = t := by
  let φ := kernelUnitsEquiv P
  have h : ∀ i, ∃ v : kˣ, v ^ N = φ t i := fun i => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((φ t i : kˣ) : k) hN
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hN.ne'] at hz
      exact (φ t i).ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hz])⟩
  choose v hv using h
  refine ⟨φ.symm v, φ.injective ?_⟩
  rw [_root_.map_pow, MulEquiv.apply_symm_apply]
  funext i
  rw [Pi.pow_apply, hv]

/-- The quotient map is surjective on torsion points: lift a point over the algebraically
closed field `k`, then correct the lift by an `N`-th root in the divisible kernel. -/
theorem levelMap_quotient_surjective {N : ℕ} (hN : 0 < N) :
    Function.Surjective (levelMap (basePoint k) (quotientHom P) N) := by
  intro b
  let q := quotientHom P
  let ιq := kernelι q
  let bv : basePoint k ⟶ P.quotient.X := (Additive.toMul b).val
  have : Smooth q.hom.hom.left := P.smooth
  have : Surjective q.hom.hom.left := P.surjective
  obtain ⟨a, ha⟩ :=
    Langlands.exists_point_lift_of_locallyOfFiniteType_surjective q.hom.hom.left bv.left
  have hw : a ≫ G.X.hom = (basePoint k).hom := by
    rw [← Over.w q.hom.hom, ← Category.assoc, ha, Over.w bv]
  let g : basePoint k ⟶ G.X := Over.homMk a hw
  have hgb : g ≫ q.hom.hom = bv := Over.OverMorphism.ext ha
  let φq : (basePoint k ⟶ G.X) →* (basePoint k ⟶ P.quotient.X) :=
    ((yonedaGrp.map q).app (.op (basePoint k))).hom
  let φι : (basePoint k ⟶ (GroupScheme.kernel q).X) →* (basePoint k ⟶ G.X) :=
    ((yonedaGrp.map ιq).app (.op (basePoint k))).hom
  have hφq : ∀ x, φq x = x ≫ q.hom.hom := fun _ => rfl
  have hφι : ∀ x, φι x = x ≫ ιq.hom.hom := fun _ => rfl
  have hqι : ∀ s, φq (φι s) = 1 := fun s => (kernelPointsEquiv q (basePoint k) s).property
  have hb : bv ^ N = 1 := (mem_levelGroup _ (basePoint k) N bv).mp (Additive.toMul b).property
  have hgN : φq (g ^ N) = 1 := by rw [_root_.map_pow, hφq, hgb, hb]
  let t : basePoint k ⟶ (GroupScheme.kernel q).X :=
    (kernelPointsEquiv q (basePoint k)).symm ⟨_, hgN⟩
  have ht : φι t = g ^ N :=
    congrArg Subtype.val ((kernelPointsEquiv q (basePoint k)).apply_symm_apply ⟨_, hgN⟩)
  obtain ⟨s, hs⟩ := kernel_pow_surjective P hN t
  let g' := g * (φι s)⁻¹
  have hg'q : φq g' = bv := by
    rw [_root_.map_mul, _root_.map_inv, hqι, inv_one, mul_one, hφq, hgb]
  have hg'N : g' ^ N = 1 := by
    rw [mul_pow, inv_pow, ← _root_.map_pow, hs, ht, mul_inv_cancel]
  refine ⟨Additive.ofMul ⟨g', (mem_levelGroup _ (basePoint k) N g').mpr hg'N⟩, ?_⟩
  apply toSection_injective _ (basePoint k) N
  exact hg'q

/-- The torsion points of the kernel at level `ℓ ^ m` are free of rank `μ` over `ℤ/ℓ^m`. -/
theorem kernel_level_linearEquiv (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (m : ℕ) :
    Nonempty ((Fin P.torusRank → ZMod (ℓ ^ m)) ≃ₗ[ZMod (ℓ ^ m)]
      Level (GroupScheme.kernel (quotientHom P)) (basePoint k) (ℓ ^ m)) := by
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k ℓ
  let e := levelPiEquiv (kernelUnitsEquiv P) (ℓ ^ m)
  exact ⟨(LinearEquiv.funCongrLeft _ _ Equiv.ulift).trans
    ((LinearEquiv.piCongrRight fun _ => rankOneEquiv hζ m).trans
      (e.symm.toLinearEquiv (ZMod.map_smul e.symm)))⟩

/-- The torsion points of the abelian quotient at level `ℓ ^ m` are free of rank `2 α` over
`ℤ/ℓ^m`, where `α` is its dimension. -/
theorem quotient_level_linearEquiv (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (α : ℕ)
    (hα : P.quotient.HasRelativeDimension α) (m : ℕ) :
    Nonempty ((Fin (2 * α) → ZMod (ℓ ^ m)) ≃ₗ[ZMod (ℓ ^ m)]
      Level P.quotient.toGrp (basePoint k) (ℓ ^ m)) := by
  have hunit : IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (CommRingCat.of k), ⊤)) := by
    rw [← isUnit_map_iff (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv,
      _root_.map_natCast, Nat.cast_pow]
    exact (pow_ne_zero m hℓ).isUnit
  exact (Langlands.AbelianScheme.Tate.geometricTorsionRank _ P.quotient α hα (ℓ ^ m)
    (pow_pos (Fact.out : ℓ.Prime).pos m) hunit k (𝟙 _)).1

/-- The torsion points of `G` at level `ℓ ^ m` are free of rank `μ + 2 α` over `ℤ/ℓ^m`. -/
theorem level_linearEquiv (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (α : ℕ)
    (hα : P.quotient.HasRelativeDimension α) (m : ℕ) :
    Nonempty ((Fin (P.torusRank + 2 * α) → ZMod (ℓ ^ m)) ≃ₗ[ZMod (ℓ ^ m)]
      Level G.toGrp (basePoint k) (ℓ ^ m)) := by
  obtain ⟨eA⟩ := kernel_level_linearEquiv P ℓ hℓ m
  obtain ⟨eC⟩ := quotient_level_linearEquiv P ℓ hℓ α hα m
  have hN : 0 < ℓ ^ m := pow_pos (Fact.out : ℓ.Prime).pos m
  exact nonempty_linearEquiv_of_exact
    (f := (levelMap (basePoint k) (kernelι (quotientHom P)) (ℓ ^ m)).toZModLinearMap (ℓ ^ m))
    (g := (levelMap (basePoint k) (quotientHom P) (ℓ ^ m)).toZModLinearMap (ℓ ^ m))
    (levelMap_kernelι_injective P _) (levelMap_exact P _) (levelMap_quotient_surjective P hN)
    eA eC

end AlgClosed

end SplitSemiabelianTateRank

open SplitSemiabelianTateRank in
/-- SGA 7 I, IX (2.1.8) and (2.1.11) for an extension of an abelian variety by a split torus
over an algebraically closed field: the rational `ℓ`-adic Tate module has dimension
`2 n - μ`. -/
theorem splitSemiabelianTateRank : SplitSemiabelianTateRankStatement.{u} := by
  intro k _ _ ℓ _ hℓ G n hn P
  obtain ⟨α, hα⟩ := dimension_quotient_exists P
  have hcard : ∀ m, Nat.card (GroupScheme.Tate.Level G.toGrp (basePoint k) (ℓ ^ m)) =
      (ℓ ^ m) ^ (P.torusRank + 2 * α) := fun m => by
    obtain ⟨e⟩ := level_linearEquiv P ℓ hℓ α hα m
    rw [← Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  obtain ⟨e⟩ := GroupScheme.Tate.PrimeAdic.integral_linearEquiv_of_level hcard
    (level_linearEquiv P ℓ hℓ α hα)
  obtain ⟨hfin, hrank⟩ := GroupScheme.Tate.PrimeAdic.rational_finrank_of_linearEquiv e
  refine ⟨hfin, ?_⟩
  have hdim := relativeDimension_eq P n hn α hα
  rw [hrank]
  omega

end Langlands.AbelianScheme
