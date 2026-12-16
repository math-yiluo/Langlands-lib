import Langlands.GroupScheme.Lie.VectorAction
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.CocharacterAffineTransport
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.AlgebraicGeometry.AffinePointGluing

/-! # Realizing the adjoint action and scalar dilations on the Lie scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Opposite Langlands.AlgebraicGeometry.AffinePoints
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Lie

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]

-- Express affine gluing and detection using the same test objects as `vectorPoints`.
private theorem affine_ext {X Y : Over (Spec R)} {f g : X ⟶ Y}
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A]
      (p : (algSpec R).obj (op (CommAlgCat.of R A)) ⟶ X), p ≫ f = p ≫ g) : f = g :=
  over_hom_ext (R := R) h

private theorem affine_glue {X Y : Over (Spec R)}
    (F : ∀ (A : Type u) [CommRing A] [Algebra R A],
      ((algSpec R).obj (op (CommAlgCat.of R A)) ⟶ X) →
      ((algSpec R).obj (op (CommAlgCat.of R A)) ⟶ Y))
    (h : ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
      (f : A →ₐ[R] B) (p : (algSpec R).obj (op (CommAlgCat.of R A)) ⟶ X),
      F B ((algSpec R).map (CommAlgCat.ofHom f).op ≫ p) =
        (algSpec R).map (CommAlgCat.ofHom f).op ≫ F A p) :
    ∃ m : X ⟶ Y, ∀ (A : Type u) [CommRing A] [Algebra R A]
      (p : (algSpec R).obj (op (CommAlgCat.of R A)) ⟶ X), p ≫ m = F A p :=
  exists_over_hom (R := R) F h

/-- A natural family of representations on the kernels gives a left action on
    the scheme representing those kernels. -/
private theorem realize (H : GroupScheme (Spec R))
    (ρ : ∀ (A : Type u) [CommRing A] [Algebra R A],
      AffinePoints H A →* Module.End A (Additive (lieKernel G A)))
    (hρ : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (f : A →ₐ[R] B) (h : AffinePoints H A) (x : Additive (lieKernel G A)),
      lieKernelMapLinear G f (ρ A h x) = ρ B (affineMap H f h) (lieKernelMapLinear G f x)) :
    ∃ a : SchemeAction H (vectorScheme G),
      ∀ (A : Type u) [CommRing A] [Algebra R A] (h : AffinePoints H A)
        (x : Additive (lieKernel G A)), a.act h (vectorPoints G A x) =
          vectorPoints G A (ρ A h x) := by
  have nat : ∀ {A B : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
      (f : A →ₐ[R] B) (x : Additive (lieKernel G A)),
      (algSpec R).map (CommAlgCat.ofHom f).op ≫ vectorPoints G A x =
        vectorPoints G B (lieKernelMapLinear G f x) := by
    intro A B _ _ _ _ f x
    exact (vectorPoints_naturality G f x).symm
  let X := vectorScheme G
  obtain ⟨m, hm⟩ := affine_glue (X := H.X ⊗ X) (Y := X)
    (fun A _ _ p => vectorPoints G A
      (ρ A (p ≫ fst H.X X) ((vectorPoints G A).symm (p ≫ snd H.X X)))) (by
      intro A B _ _ _ _ f p
      obtain ⟨x, hx⟩ := (vectorPoints G A).surjective (p ≫ snd H.X X)
      rw [Category.assoc, Category.assoc, ← hx, nat, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, nat, hρ]
      rfl)
  have act : ∀ (A : Type u) [CommRing A] [Algebra R A] (h : AffinePoints H A)
      (x : Additive (lieKernel G A)), lift h (vectorPoints G A x) ≫ m =
        vectorPoints G A (ρ A h x) := by
    intro A _ _ h x
    rw [hm, lift_fst, lift_snd, Equiv.symm_apply_apply]
  refine ⟨schemeActionOfPointLaws (H := H) m ?_ ?_, act⟩
  · intro T v
    refine affine_ext fun A _ _ p => ?_
    obtain ⟨x, hx⟩ := (vectorPoints G A).surjective (p ≫ v)
    rw [← Category.assoc, comp_lift, MonObj.comp_one, ← hx, act, map_one]
    rfl
  · intro T h k v
    refine affine_ext fun A _ _ p => ?_
    obtain ⟨x, hx⟩ := (vectorPoints G A).surjective (p ≫ v)
    simp only [← Category.assoc, comp_lift, MonObj.comp_mul, ← hx, act, map_mul]
    rfl

/-- Unit scaling commutes with change of coefficients by semilinearity. -/
private theorem realizeDilation :
    ∃ d : SchemeAction (Gm (Spec R)).toGrp (vectorScheme G), RepresentsDilation G d := by
  let unit : ∀ (A : Type u) [CommRing A] [Algebra R A],
      AffinePoints (Gm (Spec R)).toGrp A ≃* Aˣ := fun A _ _ =>
    Gm.affinePointsEquiv ((algSpec R).obj (op (CommAlgCat.of R A))).hom
  let ρ : ∀ (A : Type u) [CommRing A] [Algebra R A],
      AffinePoints (Gm (Spec R)).toGrp A →* Module.End A (Additive (lieKernel G A)) :=
    fun A _ _ => (Algebra.lsmul A (A := A) A (Additive (lieKernel G A))).toMonoidHom.comp
      ((Units.coeHom A).comp (unit A).toMonoidHom)
  refine realize G (Gm (Spec R)).toGrp ρ ?_
  intro A B _ _ _ _ f t x
  have hu : unit B (affineMap (Gm (Spec R)).toGrp f t) =
      Units.map f.toRingHom.toMonoidHom (unit A t) :=
    Gm.affinePointsEquiv_naturality_of_left (CommRingCat.ofHom f.toRingHom)
      ((algSpec R).map (CommAlgCat.ofHom f).op) rfl t
  change lieKernelMapLinear G f ((unit A t).val • x) =
    (unit B (affineMap (Gm (Spec R)).toGrp f t)).val • lieKernelMapLinear G f x
  rw [hu, map_smulₛₗ]
  rfl

/-- The two actions commute by linearity on every affine refinement. -/
private theorem commute_of_represents (a : SchemeAction G (vectorScheme G))
    (d : SchemeAction (Gm (Spec R)).toGrp (vectorScheme G))
    (ha : RepresentsAdjoint G a) (hd : RepresentsDilation G d)
    {T : Over (Spec R)} (g : T ⟶ G.X) (t : T ⟶ (Gm (Spec R)).X)
    (v : T ⟶ vectorScheme G) : a.act g (d.act t v) = d.act t (a.act g v) := by
  refine affine_ext fun A _ _ p => ?_
  obtain ⟨x, hx⟩ := (vectorPoints G A).surjective (p ≫ v)
  simp only [SchemeAction.naturality, ← hx, ha A, hd A, map_smul]

/-- Conjugation and homotheties are commuting algebraic left actions. -/
theorem vectorAction_spec : VectorActionStatement.{u} := by
  intro R G _
  obtain ⟨a, ha⟩ := realize G G (fun A _ _ => G.adjoint A) (by
    intro A B _ _ _ _ f g x
    exact adjoint_naturality G f g x)
  obtain ⟨d, hd⟩ := realizeDilation G
  refine ⟨⟨a, d, ha, hd, commute_of_represents G a d ha hd⟩, ?_⟩
  intro A _ _ g c x
  exact (ha A g (c • x)).trans (congrArg (vectorPoints G A) (map_smul (G.adjoint A g) c x))

/-- A pair of commuting actions with the prescribed formulas on affine points. -/
def vectorActions : VectorActions G := (vectorAction_spec G).choose

/-- The adjoint action of `G` on its Lie scheme. -/
@[instance_reducible] def adjointAction : SchemeAction G (vectorScheme G) :=
  (vectorActions G).adjointAction

/-- The action by homotheties on the Lie scheme. -/
@[instance_reducible] def dilationAction : SchemeAction (Gm (Spec R)).toGrp (vectorScheme G) :=
  (vectorActions G).dilationAction

/-- On affine tests the adjoint action conjugates by the constant lift. -/
@[simp] theorem adjointAction_act_vectorPoints (A : Type u) [CommRing A] [Algebra R A]
    (g : AffinePoints G A) (x : Additive (lieKernel G A)) :
    (adjointAction G).act g (vectorPoints G A x) = vectorPoints G A (G.adjoint A g x) :=
  (vectorActions G).adjoint_spec A g x

/-- On affine tests dilation multiplies the tangent vector by the corresponding unit. -/
@[simp] theorem dilationAction_act_vectorPoints (A : Type u) [CommRing A] [Algebra R A]
    (t : AffinePoints (Gm (Spec R)).toGrp A) (x : Additive (lieKernel G A)) :
    (dilationAction G).act t (vectorPoints G A x) = vectorPoints G A
      ((Gm.affinePointsEquiv (R := CommRingCat.of A)
        ((algSpec R).obj (op (CommAlgCat.of R A))).hom t : Aˣ).val • x) :=
  (vectorActions G).dilation_spec A t x

/-- Adjoint action respects arbitrary scalars, including nonunits. -/
theorem adjointAction_act_vectorPoints_smul (A : Type u) [CommRing A] [Algebra R A]
    (g : AffinePoints G A) (c : A) (x : Additive (lieKernel G A)) :
    (adjointAction G).act g (vectorPoints G A (c • x)) =
      vectorPoints G A (c • G.adjoint A g x) :=
  (vectorAction_spec G).choose_spec A g c x

/-- The two left actions commute on points of every test scheme. -/
theorem adjointAction_dilationAction_commute {T : Over (Spec R)} (g : T ⟶ G.X)
    (t : T ⟶ (Gm (Spec R)).X) (x : T ⟶ vectorScheme G) :
    (adjointAction G).act g ((dilationAction G).act t x) =
      (dilationAction G).act t ((adjointAction G).act g x) :=
  (vectorActions G).commute g t x

end Langlands.GroupScheme.Lie
