import Langlands.AlgebraicGeometry.BirationalGroupLawDescentDatum
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Descent of solutions of birational group laws along fpqc morphisms -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AlgebraicGeometry

/-- Precomposing a product of points of a group object over `S` with a morphism of test schemes
gives the product of the precomposed points. -/
theorem overMul_left_precomp {S T T' : Scheme.{u}} (M : Over S) [MonObj M] (τ : T' ⟶ T)
    (h : T ⟶ S) (x y : T ⟶ M.left) (hx : x ≫ M.hom = h) (hy : y ≫ M.hom = h) :
    τ ≫ (lift (Over.homMk (U := Over.mk h) (V := M) x hx)
        (Over.homMk (U := Over.mk h) (V := M) y hy) ≫ μ[M]).left =
      (lift (Over.homMk (U := Over.mk (τ ≫ h)) (V := M) (τ ≫ x)
          (by rw [Category.assoc, hx]; rfl))
        (Over.homMk (U := Over.mk (τ ≫ h)) (V := M) (τ ≫ y)
          (by rw [Category.assoc, hy]; rfl)) ≫ μ[M]).left := by
  have key := MonObj.comp_mul (Over.homMk (U := Over.mk (τ ≫ h)) (V := Over.mk h) τ rfl)
    (Over.homMk (U := Over.mk h) (V := M) x hx) (Over.homMk (U := Over.mk h) (V := M) y hy)
  have := congrArg CommaMorphism.left key
  exact this

/-- The underlying morphisms of an isomorphism of group schemes compose to the identity. -/
@[reassoc (attr := simp)]
theorem groupIso_inv_hom_left {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H) :
    e.inv.hom.hom.left ≫ e.hom.hom.hom.left = 𝟙 _ := by
  rw [← Over.comp_left, ← Grp.comp_hom_hom, e.inv_hom_id]
  rfl

/-- The underlying morphisms of an isomorphism of group schemes compose to the identity. -/
@[reassoc (attr := simp)]
theorem groupIso_hom_inv_left {S : Scheme.{u}} {G H : GroupScheme S} (e : G ≅ H) :
    e.hom.hom.hom.left ≫ e.inv.hom.hom.left = 𝟙 _ := by
  rw [← Over.comp_left, ← Grp.comp_hom_hom, e.hom_inv_id]
  rfl

/-- A homomorphism of group schemes respects the structure morphisms. -/
@[reassoc (attr := simp)]
theorem groupHom_left_hom {S : Scheme.{u}} {G H : GroupScheme S} (φ : G ⟶ H) :
    φ.hom.hom.left ≫ H.X.hom = G.X.hom :=
  Over.w φ.hom.hom

namespace SolutionDescent

open GroupScheme.Descent DescentDatumConstruction

variable {S S' X : Scheme.{u}} {f : X ⟶ S} (p : S' ⟶ S) {m : BirationalGroupLaw f}
  (X₀ : X.Opens)

variable (f) in
/-- The preimage of `X₀` in `X ×_S S'`. -/
abbrev U' : (pullback f p).Opens := pullback.fst f p ⁻¹ᵁ X₀

variable (f) in
/-- The projection of the preimage of `X₀` onto `X₀`. -/
abbrev π : (U' f p X₀).toScheme ⟶ X₀.toScheme := pullback.fst f p ∣_ X₀

variable {X₀} (σ : (m' p m).Solution) (hσ : σ.domain = pullback.fst f p ⁻¹ᵁ X₀)

/-- The identification of the preimage of `X₀` with the domain of `σ`. -/
def ι'' : (U' f p X₀).toScheme ⟶ σ.domain.toScheme := (pullback f p).homOfLE hσ.ge

/-- `ι''` is the inclusion of opens. -/
@[reassoc (attr := simp)]
theorem ι''_ι : ι'' p σ hσ ≫ σ.domain.ι = (U' f p X₀).ι := Scheme.homOfLE_ι _ _

variable {D : Datum p σ.group} (s : Solution D)

/-- The embedding of the preimage of `X₀` into the base change of the descended group. -/
def k : (U' f p X₀).toScheme ⟶ ((GroupScheme.baseChange p).obj s.obj).X.left :=
  ι'' p σ hσ ≫ σ.embedding ≫ s.iso.inv.hom.hom.left

/-- The composite of `k` with the projection to the descended group. -/
def j' : (U' f p X₀).toScheme ⟶ s.obj.X.left := k p σ hσ s ≫ pullback.fst s.obj.X.hom p

/-- `k` lies over `S'`. -/
theorem k_hom : k p σ hσ s ≫ ((GroupScheme.baseChange p).obj s.obj).X.hom =
    (U' f p X₀).ι ≫ pullback.snd f p := by
  simp only [k, Category.assoc, groupHom_left_hom]
  rw [σ.embedding_comp, ι''_ι_assoc]

/-- The point of `X ×_S (S' ×_S S')` given by two points of the preimage of `X₀` with the same
image in `X₀`. -/
theorem coequalizes_aux {T : Scheme.{u}} (u₁ u₂ : T ⟶ (U' f p X₀).toScheme)
    (h : u₁ ≫ π f p X₀ = u₂ ≫ π f p X₀) :
    u₁ ≫ (U' f p X₀).ι ≫ pullback.fst f p = u₂ ≫ (U' f p X₀).ι ≫ pullback.fst f p := by
  have := congrArg (· ≫ X₀.ι) h
  simpa only [Category.assoc, morphismRestrict_ι] using this

variable (hD : (σ.baseChange (H₁ p)).Agrees (σ.baseChange (H₂ p)) D.overlap)

include hD in
/-- The morphism `j'` coequalizes the two projections of the preimage of `X₀` over `X₀`: this is
where the descent datum and its agreement with the canonical datum of `X₀ ×_S S'` enter. -/
theorem j'_coequalizes {T : Scheme.{u}} (u₁ u₂ : T ⟶ (U' f p X₀).toScheme)
    (h : u₁ ≫ π f p X₀ = u₂ ≫ π f p X₀) : u₁ ≫ j' p σ hσ s = u₂ ≫ j' p σ hσ s := by
  have hU₁ := coequalizes_aux p u₁ u₂ h
  set v₁ := u₁ ≫ (U' f p X₀).ι ≫ pullback.snd f p with hv₁
  set v₂ := u₂ ≫ (U' f p X₀).ι ≫ pullback.snd f p with hv₂
  have ht : v₁ ≫ p = v₂ ≫ p := by
    simp only [v₁, v₂, Category.assoc, ← pullback.condition]
    rw [reassoc_of% hU₁]
  let r : T ⟶ Overlap p := pullback.lift v₁ v₂ ht
  let w : T ⟶ pullback f (t₂ p) := pullback.lift (u₁ ≫ (U' f p X₀).ι ≫ pullback.fst f p) r (by
    rw [Category.assoc, Category.assoc, pullback.condition]
    simp only [r, t₂, pullback.lift_fst_assoc, v₁, Category.assoc])
  have hw₁ : w ≫ pullbackCmp f p (t₂ p) (fst p) rfl = u₁ ≫ (U' f p X₀).ι := by
    apply pullback.hom_ext
    · simp [w]
    · simp [w, r, v₁]
  have hw₂ : w ≫ pullbackCmp f p (t₂ p) (snd p) pullback.condition.symm =
      u₂ ≫ (U' f p X₀).ι := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullbackCmp_fst, w, pullback.lift_fst]
      exact hU₁
    · simp [w, r, v₂]
  let x₁ := (isPullback_morphismRestrict (pullbackCmp f p (t₂ p) (fst p) rfl) σ.domain).lift
    (u₁ ≫ ι'' p σ hσ) w (by rw [Category.assoc, ι''_ι, hw₁])
  let x₂ := (isPullback_morphismRestrict (pullbackCmp f p (t₂ p) (snd p) pullback.condition.symm)
    σ.domain).lift (u₂ ≫ ι'' p σ hσ) w (by rw [Category.assoc, ι''_ι, hw₂])
  have agree := hD T x₁ x₂ (by
    change x₁ ≫ (pullbackCmp f p (t₂ p) (fst p) rfl ⁻¹ᵁ σ.domain).ι =
      x₂ ≫ (pullbackCmp f p (t₂ p) (snd p) pullback.condition.symm ⁻¹ᵁ σ.domain).ι
    rw [IsPullback.lift_snd, IsPullback.lift_snd])
  change x₁ ≫ σ.baseChangeEmbedding (H₁ p) ≫ D.overlap.hom.hom.hom.left =
    x₂ ≫ σ.baseChangeEmbedding (H₂ p) at agree
  have hA : x₁ ≫ σ.baseChangeEmbedding (H₁ p) ≫ pullback.fst σ.group.X.hom (fst p) =
      u₁ ≫ ι'' p σ hσ ≫ σ.embedding := by
    rw [BirationalGroupLaw.Solution.baseChangeEmbedding_fst, ← Category.assoc,
      IsPullback.lift_fst, Category.assoc]
  have hB : x₁ ≫ σ.baseChangeEmbedding (H₁ p) ≫ pullback.snd σ.group.X.hom (fst p) = r := by
    rw [BirationalGroupLaw.Solution.baseChangeEmbedding_snd, ← Category.assoc,
      IsPullback.lift_snd]
    simp [w]
  have hC : x₂ ≫ σ.baseChangeEmbedding (H₂ p) ≫ pullback.fst σ.group.X.hom (snd p) =
      u₂ ≫ ι'' p σ hσ ≫ σ.embedding := by
    rw [BirationalGroupLaw.Solution.baseChangeEmbedding_fst, ← Category.assoc,
      IsPullback.lift_fst, Category.assoc]
  let P : T ⟶ pullback ((GroupScheme.baseChange p).obj s.obj).X.hom (fst p) :=
    pullback.lift (u₁ ≫ k p σ hσ s) r (by
      rw [Category.assoc, k_hom]
      simp [r, v₁])
  have hP : P ≫ ((GroupScheme.baseChange (fst p)).map s.iso.hom).hom.hom.left =
      x₁ ≫ σ.baseChangeEmbedding (H₁ p) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, baseChange_map_left_fst, P, pullback.lift_fst_assoc, k,
        groupIso_inv_hom_left, Category.comp_id]
      exact hA.symm
    · simp only [Category.assoc, baseChange_map_left_snd, P, pullback.lift_snd]
      exact hB.symm
  have hcompat := congrArg (fun φ => φ.hom.hom.left) s.compatible
  simp only [Grp.comp_hom_hom, Over.comp_left] at hcompat
  have key : P ≫ (canonicalOverlap p s.obj).hom.hom.hom.left ≫
      ((GroupScheme.baseChange (snd p)).map s.iso.hom).hom.hom.left =
        x₂ ≫ σ.baseChangeEmbedding (H₂ p) := by
    exact (congrArg (P ≫ ·) hcompat.symm).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ D.overlap.hom.hom.hom.left) hP)).trans
        ((Category.assoc _ _ _).trans agree))
  have key' := congrArg (· ≫ pullback.fst σ.group.X.hom (snd p) ≫ s.iso.inv.hom.hom.left ≫
    pullback.fst s.obj.X.hom p) key
  simp only [Category.assoc, baseChange_map_left_fst_assoc, groupIso_hom_inv_left_assoc] at key'
  rw [reassoc_of% hC] at key'
  have key2 : P ≫ pullback.fst ((GroupScheme.baseChange p).obj s.obj).X.hom (fst p) ≫
      pullback.fst s.obj.X.hom p =
        u₂ ≫ ι'' p σ hσ ≫ σ.embedding ≫ s.iso.inv.hom.hom.left ≫ pullback.fst s.obj.X.hom p :=
    (congrArg (fun φ => P ≫ φ) (canonicalOverlap_fst p s.obj)).symm.trans key'
  rw [pullback.lift_fst_assoc] at key2
  simpa only [j', k, Category.assoc] using key2

/-- Lift of a point of `X₀` over `S` to a point of its preimage over the base change of the test
scheme to `S'`. -/
def liftU {T : Scheme.{u}} (h : T ⟶ S) (v : T ⟶ X₀.toScheme) (hv : v ≫ X₀.ι ≫ f = h) :
    pullback h p ⟶ (U' f p X₀).toScheme :=
  (isPullback_morphismRestrict (pullback.fst f p) X₀).lift (pullback.fst h p ≫ v)
    (pullback.lift (pullback.fst h p ≫ v ≫ X₀.ι) (pullback.snd h p) (by
      rw [Category.assoc, Category.assoc, hv, pullback.condition]))
    (by rw [Category.assoc, pullback.lift_fst])

/-- `liftU` lies over the given point of `X₀`. -/
@[reassoc (attr := simp)]
theorem liftU_π {T : Scheme.{u}} (h : T ⟶ S) (v : T ⟶ X₀.toScheme) (hv : v ≫ X₀.ι ≫ f = h) :
    liftU p h v hv ≫ π f p X₀ = pullback.fst h p ≫ v :=
  IsPullback.lift_fst _ _ _ _

/-- The image of `liftU` in `X`. -/
@[reassoc (attr := simp)]
theorem liftU_ι_fst {T : Scheme.{u}} (h : T ⟶ S) (v : T ⟶ X₀.toScheme)
    (hv : v ≫ X₀.ι ≫ f = h) :
    liftU p h v hv ≫ (U' f p X₀).ι ≫ pullback.fst f p = pullback.fst h p ≫ v ≫ X₀.ι := by
  rw [← Category.assoc, liftU, IsPullback.lift_snd, pullback.lift_fst]

/-- The image of `liftU` in `S'`. -/
@[reassoc (attr := simp)]
theorem liftU_ι_snd {T : Scheme.{u}} (h : T ⟶ S) (v : T ⟶ X₀.toScheme)
    (hv : v ≫ X₀.ι ≫ f = h) :
    liftU p h v hv ≫ (U' f p X₀).ι ≫ pullback.snd f p = pullback.snd h p := by
  rw [← Category.assoc, liftU, IsPullback.lift_snd, pullback.lift_snd]

/-- The inverse of `ι''`. -/
def ι''' : σ.domain.toScheme ⟶ (U' f p X₀).toScheme := (pullback f p).homOfLE hσ.le

/-- `ι'''` is a right inverse of `ι''` on points. -/
theorem ι'''_ι'' (v : σ.domain.toScheme) : ι'' p σ hσ (ι''' p σ hσ v) = v := by
  have : ι''' p σ hσ ≫ ι'' p σ hσ = 𝟙 _ := by
    rw [← cancel_mono σ.domain.ι, Category.assoc, ι''_ι, Category.id_comp]
    exact Scheme.homOfLE_ι _ _
  rw [← Scheme.Hom.comp_apply, this]
  rfl

section Descended

variable [Flat p] [Surjective p] [QuasiCompact p]

/-- `π` is flat, as a base change of `p`. -/
instance π_flat : Flat (π f p X₀) :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict (pullback.fst f p) X₀).flip
    inferInstance

/-- `π` is surjective, as a base change of `p`. -/
instance π_surjective : Surjective (π f p X₀) :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict (pullback.fst f p) X₀).flip
    inferInstance

/-- `π` is quasi-compact, as a base change of `p`. -/
instance π_quasiCompact : QuasiCompact (π f p X₀) :=
  MorphismProperty.of_isPullback (isPullback_morphismRestrict (pullback.fst f p) X₀).flip
    inferInstance

/-- The descended embedding of `X₀` into the descended group. -/
def j : X₀.toScheme ⟶ s.obj.X.left :=
  EffectiveEpi.desc (π f p X₀) (j' p σ hσ s) fun g₁ g₂ h => j'_coequalizes p σ hσ s hD g₁ g₂ h

/-- The descended embedding restricts to `j'`. -/
@[reassoc (attr := simp)]
theorem π_j : π f p X₀ ≫ j p σ hσ s hD = j' p σ hσ s :=
  EffectiveEpi.fac _ _ _

/-- The descended embedding lies over `S`. -/
theorem j_comp : j p σ hσ s hD ≫ s.obj.X.hom = X₀.ι ≫ f := by
  rw [← cancel_epi (π f p X₀), π_j_assoc, morphismRestrict_ι_assoc]
  simp only [j', Category.assoc]
  rw [pullback.condition]
  have hk := k_hom p σ hσ s
  change k p σ hσ s ≫ pullback.snd s.obj.X.hom p = _ at hk
  rw [reassoc_of% hk, ← pullback.condition]

/-- The underlying morphism of the inverse of `s.iso` is an isomorphism. -/
instance iso_inv_left_isIso : IsIso s.iso.inv.hom.hom.left :=
  ⟨⟨s.iso.hom.hom.hom.left, groupIso_inv_hom_left s.iso, groupIso_hom_inv_left s.iso⟩⟩

/-- `k` is an open immersion. -/
instance k_isOpenImmersion : IsOpenImmersion (k p σ hσ s) := by
  have := σ.isOpenImmersion_embedding
  unfold k ι''
  infer_instance

/-- `k` is the base change of the descended embedding along `S' ⟶ S`. -/
theorem isPullback_k : IsPullback (k p σ hσ s) (π f p X₀) (pullback.fst s.obj.X.hom p)
    (j p σ hσ s hD) := by
  refine IsPullback.of_right ?_ (π_j p σ hσ s hD).symm
    (IsPullback.of_hasPullback s.obj.X.hom p).flip
  have hk := k_hom p σ hσ s
  change k p σ hσ s ≫ pullback.snd s.obj.X.hom p = _ at hk
  rw [hk, j_comp]
  exact ((isPullback_morphismRestrict (pullback.fst f p) X₀).paste_vert
    (IsPullback.of_hasPullback f p)).flip

/-- The descended embedding is an open immersion, by fpqc descent of open immersions. -/
theorem j_isOpenImmersion : IsOpenImmersion (j p σ hσ s hD) :=
  MorphismProperty.of_isPullback_of_descendsAlong (P := @IsOpenImmersion)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (isPullback_k p σ hσ s hD)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance

/-- The image of the descended embedding is fibrewise dense. -/
theorem j_dense : FibreGenerizationDense s.obj.X.hom (Set.range (j p σ hσ s hD)) := by
  intro g
  obtain ⟨g', hg'⟩ := (pullback.fst s.obj.X.hom p).surjective g
  obtain ⟨e₀, ⟨v, hv⟩, he₀hom, he₀sp⟩ := σ.embedding_dense (s.iso.hom.hom.hom.left g')
  have c1 : ∀ x : ↑(pullback s.obj.X.hom p),
      s.obj.X.hom (pullback.fst s.obj.X.hom p x) = p (pullback.snd s.obj.X.hom p x) := by
    intro x
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have h1 := groupHom_left_hom s.iso.inv
  have h2 := groupHom_left_hom s.iso.hom
  have c2 : ∀ x : ↑σ.group.X.left,
      pullback.snd s.obj.X.hom p (s.iso.inv.hom.hom.left x) = σ.group.X.hom x := fun x => by
    have := congrArg (fun φ => φ x) h1
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  have c3 : ∀ x : ↑(pullback s.obj.X.hom p),
      σ.group.X.hom (s.iso.hom.hom.hom.left x) = pullback.snd s.obj.X.hom p x := fun x => by
    have := congrArg (fun φ => φ x) h2
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  have c4 : s.iso.inv.hom.hom.left (s.iso.hom.hom.hom.left g') = g' := by
    have := congrArg (fun φ => φ g') (groupIso_hom_inv_left s.iso)
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  have E : ι''' p σ hσ ≫ π f p X₀ ≫ j p σ hσ s hD =
      ι''' p σ hσ ≫ ι'' p σ hσ ≫ σ.embedding ≫ s.iso.inv.hom.hom.left ≫
        pullback.fst s.obj.X.hom p := by
    rw [π_j]
    simp only [j', k, Category.assoc]
  refine ⟨pullback.fst s.obj.X.hom p (s.iso.inv.hom.hom.left e₀),
    ⟨π f p X₀ (ι''' p σ hσ v), ?_⟩, ?_, ?_⟩
  · have := congrArg (fun φ => φ v) E
    simp only [Scheme.Hom.comp_apply] at this
    rw [ι'''_ι'', hv] at this
    exact this
  · calc s.obj.X.hom (pullback.fst s.obj.X.hom p (s.iso.inv.hom.hom.left e₀))
        = p (pullback.snd s.obj.X.hom p (s.iso.inv.hom.hom.left e₀)) := c1 _
      _ = p (σ.group.X.hom e₀) := congrArg p (c2 e₀)
      _ = p (σ.group.X.hom (s.iso.hom.hom.hom.left g')) := congrArg p he₀hom
      _ = p (pullback.snd s.obj.X.hom p g') := congrArg p (c3 g')
      _ = s.obj.X.hom (pullback.fst s.obj.X.hom p g') := (c1 g').symm
      _ = s.obj.X.hom g := by rw [hg']
  · have := (he₀sp.map (s.iso.inv.hom.hom.left).continuous).map
      (pullback.fst s.obj.X.hom p).continuous
    rw [c4, hg'] at this
    exact this

/-- `j_mul_eq` after base change of the test scheme along `S' ⟶ S`, for an arbitrary
structure morphism `h` of the test scheme. -/
theorem j_mul_eq_aux (T : Scheme.{u}) (a₀ : T ⟶ m.domain.toScheme) (x y z : T ⟶ X₀.toScheme)
    (hx : a₀ ≫ m.domain.ι ≫ pullback.fst f f = x ≫ X₀.ι)
    (hy : a₀ ≫ m.domain.ι ≫ pullback.snd f f = y ≫ X₀.ι) (hz : a₀ ≫ m.mul = z ≫ X₀.ι)
    (h : T ⟶ S) (hxh : x ≫ X₀.ι ≫ f = h) (hyh : y ≫ X₀.ι ≫ f = h) (hzh : z ≫ X₀.ι ≫ f = h)
    (hx' : (x ≫ j p σ hσ s hD) ≫ s.obj.X.hom = h)
    (hy' : (y ≫ j p σ hσ s hD) ≫ s.obj.X.hom = h) :
    pullback.fst h p ≫ z ≫ j p σ hσ s hD =
      pullback.fst h p ≫ (lift (Over.homMk (U := Over.mk h) (V := s.obj.X) (x ≫ j p σ hσ s hD) hx')
        (Over.homMk (U := Over.mk h) (V := s.obj.X) (y ≫ j p σ hσ s hD) hy') ≫
          μ[s.obj.X]).left := by
  let x' := liftU p h x hxh
  let y' := liftU p h y hyh
  let z' := liftU p h z hzh
  let a₀' : pullback h p ⟶ (m.baseChangeDomain (h₀ p)).toScheme :=
    (isPullback_morphismRestrict (prodMap (h₀ p)) m.domain).lift (pullback.fst h p ≫ a₀)
      (pullback.lift (x' ≫ (U' f p X₀).ι) (y' ≫ (U' f p X₀).ι) (by simp [x', y']))
      (by
        apply pullback.hom_ext
        · simp only [Category.assoc, prodMap_fst, pullback.lift_fst_assoc, x', liftU_ι_fst, hx]
        · simp only [Category.assoc, prodMap_snd, pullback.lift_snd_assoc, y', liftU_ι_fst,
            hy])
  have ha₀ : a₀' ≫ (m.baseChangeDomain (h₀ p)).ι =
      pullback.lift (x' ≫ (U' f p X₀).ι) (y' ≫ (U' f p X₀).ι) (by simp [x', y']) :=
    IsPullback.lift_snd _ _ _ _
  have ha₀r : a₀' ≫ (prodMap (h₀ p) ∣_ m.domain) = pullback.fst h p ≫ a₀ :=
    IsPullback.lift_fst _ _ _ _
  have hx₁ : a₀' ≫ (m.baseChangeDomain (h₀ p)).ι ≫ pullback.fst _ _ =
      (x' ≫ ι'' p σ hσ) ≫ σ.domain.ι := by
    rw [reassoc_of% ha₀, pullback.lift_fst, Category.assoc, ι''_ι]
  have hy₁ : a₀' ≫ (m.baseChangeDomain (h₀ p)).ι ≫ pullback.snd _ _ =
      (y' ≫ ι'' p σ hσ) ≫ σ.domain.ι := by
    rw [reassoc_of% ha₀, pullback.lift_snd, Category.assoc, ι''_ι]
  have hz₁ : a₀' ≫ m.baseChangeMul (h₀ p) = (z' ≫ ι'' p σ hσ) ≫ σ.domain.ι := by
    rw [Category.assoc, ι''_ι]
    apply pullback.hom_ext
    · rw [Category.assoc, BirationalGroupLaw.baseChangeMul_a, reassoc_of% ha₀r, hz]
      simp [z']
    · rw [Category.assoc, BirationalGroupLaw.baseChangeMul_comp, reassoc_of% ha₀,
        pullback.lift_fst_assoc]
      simp [x', z']
  have hU : ((x' ≫ ι'' p σ hσ) ≫ σ.embedding) ≫ σ.group.X.hom =
      (x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p := by
    rw [Category.assoc, σ.embedding_comp]
  have hV : ((y' ≫ ι'' p σ hσ) ≫ σ.embedding) ≫ σ.group.X.hom =
      (x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p := by
    rw [Category.assoc, σ.embedding_comp]
    simp [x', y']
  have key : (z' ≫ ι'' p σ hσ) ≫ σ.embedding =
      (lift (Over.homMk (U := Over.mk ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p))
          (V := σ.group.X) ((x' ≫ ι'' p σ hσ) ≫ σ.embedding) hU)
        (Over.homMk (U := Over.mk ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p))
          (V := σ.group.X) ((y' ≫ ι'' p σ hσ) ≫ σ.embedding) hV) ≫ μ[σ.group.X]).left :=
    σ.mul_eq _ a₀' _ _ _ hx₁ hy₁ hz₁
  have h1 := groupHom_left_hom s.iso.inv
  change s.iso.inv.hom.hom.left ≫ pullback.snd s.obj.X.hom p = σ.group.X.hom at h1
  have hu : ((x' ≫ ι'' p σ hσ) ≫ σ.embedding ≫ s.iso.inv.hom.hom.left) ≫
      pullback.snd s.obj.X.hom p = (x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p := by
    simp only [Category.assoc]
    rw [h1, σ.embedding_comp]
  have hv : ((y' ≫ ι'' p σ hσ) ≫ σ.embedding ≫ s.iso.inv.hom.hom.left) ≫
      pullback.snd s.obj.X.hom p = (x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p := by
    simp only [Category.assoc]
    rw [h1, σ.embedding_comp]
    simp [x', y']
  have M := MonObj.mul_comp
    (Over.homMk (U := Over.mk ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p))
      (V := σ.group.X) ((x' ≫ ι'' p σ hσ) ≫ σ.embedding) hU)
    (Over.homMk (U := Over.mk ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p))
      (V := σ.group.X) ((y' ≫ ι'' p σ hσ) ≫ σ.embedding) hV) s.iso.inv.hom.hom
  have M1 : (Over.homMk (U := Over.mk ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p))
      (V := σ.group.X) ((x' ≫ ι'' p σ hσ) ≫ σ.embedding) hU) ≫ s.iso.inv.hom.hom =
        Over.homMk (U := Over.mk ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p))
          (V := ((GroupScheme.baseChange p).obj s.obj).X)
          ((x' ≫ ι'' p σ hσ) ≫ σ.embedding ≫ s.iso.inv.hom.hom.left) hu := by
    apply Over.OverMorphism.ext
    simp
  have M2 : (Over.homMk (U := Over.mk ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p))
      (V := σ.group.X) ((y' ≫ ι'' p σ hσ) ≫ σ.embedding) hV) ≫ s.iso.inv.hom.hom =
        Over.homMk (U := Over.mk ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p))
          (V := ((GroupScheme.baseChange p).obj s.obj).X)
          ((y' ≫ ι'' p σ hσ) ≫ σ.embedding ≫ s.iso.inv.hom.hom.left) hv := by
    apply Over.OverMorphism.ext
    simp
  rw [M1, M2] at M
  have ML := congrArg CommaMorphism.left M
  have N := baseChange_mul_fst p s.obj (pullback h p) _ _ _ hu hv
  have P := overMul_left_precomp s.obj.X (pullback.fst h p) h (x ≫ j p σ hσ s hD)
    (y ≫ j p σ hσ s hD) hx' hy'
  have E : pullback.fst h p ≫ z ≫ j p σ hσ s hD =
      ((z' ≫ ι'' p σ hσ) ≫ σ.embedding) ≫ s.iso.inv.hom.hom.left ≫
        pullback.fst s.obj.X.hom p := by
    have := liftU_π_assoc p h z hzh (j p σ hσ s hD)
    rw [π_j] at this
    simp only [j', k, Category.assoc] at this ⊢
    exact this.symm
  have Ex : ((x' ≫ ι'' p σ hσ) ≫ σ.embedding ≫ s.iso.inv.hom.hom.left) ≫
      pullback.fst s.obj.X.hom p = pullback.fst h p ≫ x ≫ j p σ hσ s hD := by
    have := liftU_π_assoc p h x hxh (j p σ hσ s hD)
    rw [π_j] at this
    simp only [j', k, Category.assoc] at this ⊢
    exact this
  have Ey : ((y' ≫ ι'' p σ hσ) ≫ σ.embedding ≫ s.iso.inv.hom.hom.left) ≫
      pullback.fst s.obj.X.hom p = pullback.fst h p ≫ y ≫ j p σ hσ s hD := by
    have := liftU_π_assoc p h y hyh (j p σ hσ s hD)
    rw [π_j] at this
    simp only [j', k, Category.assoc] at this ⊢
    exact this
  have Ee : ((x' ≫ ι'' p σ hσ) ≫ σ.domain.ι ≫ pullback.snd f p) ≫ p = pullback.fst h p ≫ h := by
    simp only [Category.assoc, ι''_ι_assoc, x', liftU_ι_snd]
    exact pullback.condition.symm
  refine E.trans ?_
  rw [key]
  refine Eq.trans ?_ P.symm
  refine Eq.trans ?_ (Eq.trans N ?_)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst s.obj.X.hom p) ML)
  · exact overMul_left_congr s.obj.X Ee Ex Ey _ _ _ _

/-- The descended embedding is compatible with the law and the group law. -/
theorem j_mul_eq (T : Scheme.{u}) (a₀ : T ⟶ m.domain.toScheme) (x y z : T ⟶ X₀.toScheme)
    (hx : a₀ ≫ m.domain.ι ≫ pullback.fst f f = x ≫ X₀.ι)
    (hy : a₀ ≫ m.domain.ι ≫ pullback.snd f f = y ≫ X₀.ι) (hz : a₀ ≫ m.mul = z ≫ X₀.ι)
    (hx' : (x ≫ j p σ hσ s hD) ≫ s.obj.X.hom = x ≫ X₀.ι ≫ f)
    (hy' : (y ≫ j p σ hσ s hD) ≫ s.obj.X.hom = x ≫ X₀.ι ≫ f) :
    z ≫ j p σ hσ s hD =
      (lift (Over.homMk (U := Over.mk (x ≫ X₀.ι ≫ f)) (V := s.obj.X) (x ≫ j p σ hσ s hD) hx')
        (Over.homMk (U := Over.mk (x ≫ X₀.ι ≫ f)) (V := s.obj.X) (y ≫ j p σ hσ s hD) hy') ≫
          μ[s.obj.X]).left := by
  have hyf : y ≫ X₀.ι ≫ f = x ≫ X₀.ι ≫ f := by
    rw [← reassoc_of% hy, ← reassoc_of% hx, pullback.condition]
  have hzf : z ≫ X₀.ι ≫ f = x ≫ X₀.ι ≫ f := by
    rw [← reassoc_of% hz, m.mul_comp, reassoc_of% hx]
  exact (cancel_epi (pullback.fst (x ≫ X₀.ι ≫ f) p)).mp
    (j_mul_eq_aux p σ hσ s hD T a₀ x y z hx hy hz _ rfl hyf hzf hx' hy')

/-- The solution of `m` with domain `X₀` obtained by descending the embedding of `σ`. -/
def solution (hX₀ : FibreGenerizationDense f (X₀ : Set X)) (hsm : Smooth s.obj.X.hom)
    (hse : IsSeparated s.obj.X.hom) (hlft : LocallyOfFiniteType s.obj.X.hom)
    (hqc : QuasiCompact s.obj.X.hom) : m.Solution where
  group := s.obj
  smooth := hsm
  isSeparated := hse
  locallyOfFiniteType := hlft
  quasiCompact := hqc
  domain := X₀
  domain_dense := hX₀
  embedding := j p σ hσ s hD
  embedding_comp := j_comp p σ hσ s hD
  isOpenImmersion_embedding := j_isOpenImmersion p σ hσ s hD
  embedding_dense := j_dense p σ hσ s hD
  mul_eq T a x y z hx hy hz := j_mul_eq p σ hσ s hD T a x y z hx hy hz _ _

/-- The domain of the descended solution is `X₀`. -/
theorem solution_domain (hX₀ : FibreGenerizationDense f (X₀ : Set X))
    (hsm : Smooth s.obj.X.hom) (hse : IsSeparated s.obj.X.hom)
    (hlft : LocallyOfFiniteType s.obj.X.hom) (hqc : QuasiCompact s.obj.X.hom) :
    (solution p σ hσ s hD hX₀ hsm hse hlft hqc).domain = X₀ := rfl

end Descended

end SolutionDescent

end Langlands.AlgebraicGeometry
