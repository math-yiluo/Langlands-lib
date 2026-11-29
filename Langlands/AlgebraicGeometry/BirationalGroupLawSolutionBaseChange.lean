import Langlands.AlgebraicGeometry.BirationalGroupLawBaseChange
import Langlands.AbelianScheme.KernelBaseChange

/-! # Base change of solutions of birational group laws -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AlgebraicGeometry

/-- The product of two points of a group object over `S` given by morphisms of schemes depends
only on the underlying morphisms, not on the chosen presentation of the structure morphism of
the test scheme. -/
theorem overMul_left_congr {S T : Scheme.{u}} (M : Over S) [MonObj M] {h₁ h₂ : T ⟶ S}
    {x₁ x₂ y₁ y₂ : T ⟶ M.left} (e : h₁ = h₂) (ex : x₁ = x₂) (ey : y₁ = y₂)
    (hx₁ : x₁ ≫ M.hom = h₁) (hy₁ : y₁ ≫ M.hom = h₁)
    (hx₂ : x₂ ≫ M.hom = h₂) (hy₂ : y₂ ≫ M.hom = h₂) :
    (lift (Over.homMk (U := Over.mk h₁) (V := M) x₁ hx₁)
        (Over.homMk (U := Over.mk h₁) (V := M) y₁ hy₁) ≫ μ[M]).left =
      (lift (Over.homMk (U := Over.mk h₂) (V := M) x₂ hx₂)
        (Over.homMk (U := Over.mk h₂) (V := M) y₂ hy₂) ≫ μ[M]).left := by
  subst e ex ey
  rfl

/-- The projection to `G` of a product of points of the base change `G ×_S S'` is the product
of their projections. -/
theorem baseChange_mul_fst {S S' : Scheme.{u}} (g : S' ⟶ S) (G : GroupScheme S) (T : Scheme.{u})
    (t : T ⟶ S') (x y : T ⟶ pullback G.X.hom g) (hx : x ≫ pullback.snd G.X.hom g = t)
    (hy : y ≫ pullback.snd G.X.hom g = t) :
    (lift (Over.homMk (U := Over.mk t) (V := ((GroupScheme.baseChange g).obj G).X) x hx)
        (Over.homMk (U := Over.mk t) (V := ((GroupScheme.baseChange g).obj G).X) y hy) ≫
          μ[((GroupScheme.baseChange g).obj G).X]).left ≫ pullback.fst G.X.hom g =
      (lift (Over.homMk (U := Over.mk (t ≫ g)) (V := G.X) (x ≫ pullback.fst G.X.hom g)
          (by rw [Category.assoc, pullback.condition, reassoc_of% hx]; rfl))
        (Over.homMk (U := Over.mk (t ≫ g)) (V := G.X) (y ≫ pullback.fst G.X.hom g)
          (by rw [Category.assoc, pullback.condition, reassoc_of% hy]; rfl)) ≫ μ[G.X]).left := by
  have key := (GroupScheme.baseChangePointsEquiv g G (Over.mk t)).map_mul
    (Over.homMk (U := Over.mk t) (V := ((GroupScheme.baseChange g).obj G).X) x hx)
    (Over.homMk (U := Over.mk t) (V := ((GroupScheme.baseChange g).obj G).X) y hy)
  have := congrArg CommaMorphism.left key
  exact this

namespace BirationalGroupLaw.Solution

variable {S S' X X' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X}
  {m : BirationalGroupLaw f}

/-- The embedding of the preimage of the domain into the base-changed group. -/
def baseChangeEmbedding (σ : m.Solution) (h : IsPullback a f' f g) :
    (a ⁻¹ᵁ σ.domain).toScheme ⟶ pullback σ.group.X.hom g :=
  pullback.lift ((a ∣_ σ.domain) ≫ σ.embedding) ((a ⁻¹ᵁ σ.domain).ι ≫ f') (by
    rw [Category.assoc, σ.embedding_comp, morphismRestrict_ι_assoc, Category.assoc, h.w])

/-- The base-changed embedding lies over the original embedding. -/
@[reassoc (attr := simp)]
theorem baseChangeEmbedding_fst (σ : m.Solution) (h : IsPullback a f' f g) :
    σ.baseChangeEmbedding h ≫ pullback.fst σ.group.X.hom g = (a ∣_ σ.domain) ≫ σ.embedding :=
  pullback.lift_fst _ _ _

/-- The base-changed embedding respects the structure morphisms to `S'`. -/
@[reassoc (attr := simp)]
theorem baseChangeEmbedding_snd (σ : m.Solution) (h : IsPullback a f' f g) :
    σ.baseChangeEmbedding h ≫ pullback.snd σ.group.X.hom g = (a ⁻¹ᵁ σ.domain).ι ≫ f' :=
  pullback.lift_snd _ _ _

/-- The base-changed embedding is the base change of the embedding along the projection of
the base-changed group. -/
theorem isPullback_baseChangeEmbedding (σ : m.Solution) (h : IsPullback a f' f g) :
    IsPullback (a ∣_ σ.domain) (σ.baseChangeEmbedding h) σ.embedding
      (pullback.fst σ.group.X.hom g) := by
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback σ.group.X.hom g)
  · rw [baseChangeEmbedding_snd, σ.embedding_comp]
    exact (isPullback_morphismRestrict a σ.domain).paste_vert h
  · exact (baseChangeEmbedding_fst σ h).symm

/-- The compatibility `mul_eq` of the base-changed solution, with the domains written
explicitly. -/
theorem baseChange_mul_eq (σ : m.Solution) (h : IsPullback a f' f g) (T : Scheme.{u})
    (a' : T ⟶ (m.baseChangeDomain h).toScheme) (x' y' z' : T ⟶ (a ⁻¹ᵁ σ.domain).toScheme)
    (hx : a' ≫ (m.baseChangeDomain h).ι ≫ pullback.fst f' f' = x' ≫ (a ⁻¹ᵁ σ.domain).ι)
    (hy : a' ≫ (m.baseChangeDomain h).ι ≫ pullback.snd f' f' = y' ≫ (a ⁻¹ᵁ σ.domain).ι)
    (hz : a' ≫ m.baseChangeMul h = z' ≫ (a ⁻¹ᵁ σ.domain).ι)
    (hx' : (x' ≫ σ.baseChangeEmbedding h) ≫ pullback.snd σ.group.X.hom g =
      x' ≫ (a ⁻¹ᵁ σ.domain).ι ≫ f')
    (hy' : (y' ≫ σ.baseChangeEmbedding h) ≫ pullback.snd σ.group.X.hom g =
      x' ≫ (a ⁻¹ᵁ σ.domain).ι ≫ f') :
    z' ≫ σ.baseChangeEmbedding h =
      (lift
          (Over.homMk (U := Over.mk (x' ≫ (a ⁻¹ᵁ σ.domain).ι ≫ f'))
            (V := ((GroupScheme.baseChange g).obj σ.group).X) (x' ≫ σ.baseChangeEmbedding h) hx')
          (Over.homMk (U := Over.mk (x' ≫ (a ⁻¹ᵁ σ.domain).ι ≫ f'))
            (V := ((GroupScheme.baseChange g).obj σ.group).X) (y' ≫ σ.baseChangeEmbedding h) hy')
        ≫ μ[((GroupScheme.baseChange g).obj σ.group).X]).left := by
  have hx₀ : (a' ≫ (prodMap h ∣_ m.domain)) ≫ m.domain.ι ≫ pullback.fst f f =
      (x' ≫ (a ∣_ σ.domain)) ≫ σ.domain.ι := by
    simp only [Category.assoc, morphismRestrict_ι_assoc, morphismRestrict_ι, prodMap_fst]
    rw [reassoc_of% hx]
  have hy₀ : (a' ≫ (prodMap h ∣_ m.domain)) ≫ m.domain.ι ≫ pullback.snd f f =
      (y' ≫ (a ∣_ σ.domain)) ≫ σ.domain.ι := by
    simp only [Category.assoc, morphismRestrict_ι_assoc, morphismRestrict_ι, prodMap_snd]
    rw [reassoc_of% hy]
  have hz₀ : (a' ≫ (prodMap h ∣_ m.domain)) ≫ m.mul = (z' ≫ (a ∣_ σ.domain)) ≫ σ.domain.ι := by
    simp only [Category.assoc, morphismRestrict_ι]
    rw [← BirationalGroupLaw.baseChangeMul_a, reassoc_of% hz]
  have key := σ.mul_eq T _ _ _ _ hx₀ hy₀ hz₀
  apply pullback.hom_ext
  · have hmf := baseChange_mul_fst g σ.group T _ (x' ≫ σ.baseChangeEmbedding h)
      (y' ≫ σ.baseChangeEmbedding h) hx' hy'
    refine Eq.trans ?_ hmf.symm
    rw [Category.assoc, baseChangeEmbedding_fst, ← Category.assoc, key]
    apply overMul_left_congr
    · simp only [Category.assoc, morphismRestrict_ι_assoc, h.w, Over.mk_hom]
    · simp
    · simp
  · rw [Category.assoc, baseChangeEmbedding_snd]
    have hw := Over.w (lift
          (Over.homMk (U := Over.mk (x' ≫ (a ⁻¹ᵁ σ.domain).ι ≫ f'))
            (V := ((GroupScheme.baseChange g).obj σ.group).X) (x' ≫ σ.baseChangeEmbedding h) hx')
          (Over.homMk (U := Over.mk (x' ≫ (a ⁻¹ᵁ σ.domain).ι ≫ f'))
            (V := ((GroupScheme.baseChange g).obj σ.group).X) (y' ≫ σ.baseChangeEmbedding h) hy')
        ≫ μ[((GroupScheme.baseChange g).obj σ.group).X])
    refine Eq.trans ?_ hw.symm
    rw [← Category.assoc, ← hz, Category.assoc, BirationalGroupLaw.baseChangeMul_comp,
      reassoc_of% hx]
    rfl

/-- The base change of a solution along a cartesian square `X' = X ×_S S'` is a solution of the
base-changed law. -/
def baseChange (σ : m.Solution) (h : IsPullback a f' f g) : (m.baseChange h).Solution where
  group := (GroupScheme.baseChange g).obj σ.group
  smooth := by
    have := σ.smooth
    change Smooth (pullback.snd σ.group.X.hom g)
    infer_instance
  isSeparated := by
    have := σ.isSeparated
    change IsSeparated (pullback.snd σ.group.X.hom g)
    infer_instance
  locallyOfFiniteType := by
    have := σ.locallyOfFiniteType
    change LocallyOfFiniteType (pullback.snd σ.group.X.hom g)
    infer_instance
  quasiCompact := by
    have := σ.quasiCompact
    change QuasiCompact (pullback.snd σ.group.X.hom g)
    infer_instance
  domain := a ⁻¹ᵁ σ.domain
  domain_dense := FibreGenerizationDense.of_isPullback h σ.domain_dense
  embedding := σ.baseChangeEmbedding h
  embedding_comp := baseChangeEmbedding_snd σ h
  isOpenImmersion_embedding := by
    have := σ.isOpenImmersion_embedding
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (σ.isPullback_baseChangeEmbedding h) this
  embedding_dense := by
    refine (FibreGenerizationDense.of_isPullback (IsPullback.of_hasPullback σ.group.X.hom g)
      σ.embedding_dense).mono ?_
    rw [← Set.image_univ, ← Scheme.image_preimage_eq_of_isPullback
      (σ.isPullback_baseChangeEmbedding h)]
    exact Set.image_subset_range _ _
  mul_eq := fun T a' x' y' z' hx hy hz => σ.baseChange_mul_eq h T a' x' y' z' hx hy hz _ _

/-- The domain of the base-changed solution. -/
@[simp] theorem baseChange_domain (σ : m.Solution) (h : IsPullback a f' f g) :
    (σ.baseChange h).domain = a ⁻¹ᵁ σ.domain := rfl

/-- The group of the base-changed solution. -/
@[simp] theorem baseChange_group (σ : m.Solution) (h : IsPullback a f' f g) :
    (σ.baseChange h).group = (GroupScheme.baseChange g).obj σ.group := rfl

/-- The embedding of the base-changed solution. -/
@[simp] theorem baseChange_embedding (σ : m.Solution) (h : IsPullback a f' f g) :
    (σ.baseChange h).embedding = σ.baseChangeEmbedding h := rfl

end BirationalGroupLaw.Solution

end Langlands.AlgebraicGeometry
