import Langlands.Ngo.Hitchin.TameInertiaTraceOnCover
import Langlands.Ngo.Hitchin.TameInertiaUnitWeights
import Langlands.Ngo.Hitchin.TameInertiaAverageSmooth

/-! # Neutral presentations for the induced action with tame inertia -/

noncomputable section
universe u v w e
open CategoryTheory AlgebraicGeometry Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin
namespace TameInertia

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {S Z : Scheme.{u}} {p : Z ⟶ S} {J K : CommGroupScheme S}
  {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {N : Type e} [AddCommGroup N] (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
  (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (ρ : Representation ℤ G N)

private def tuple (T : Over S) :
    (T ⟶ K.X) ≃* (I → Γ(((Over.pullback p).obj T).left, ⊤)ˣ) :=
  (D.pointsEquiv T).trans (MulEquiv.piCongrRight fun _ ↦ E.points T)

private theorem reduced_tuple {T U : Over S} (t : U ⟶ T) (x : T ⟶ K.X) :
    reduction K t x = 1 ↔ ∀ j, ((Over.pullback p).map t).left.appTop.hom
      (tuple E D T x j).val = 1 := by
  rw [← (tuple E D U).injective.eq_iff, map_one, funext_iff]
  apply forall_congr'
  intro j
  change E.points U ((t ≫ x) ≫ (CommGroupScheme.groupHom (D.proj j)).hom.hom) = 1 ↔ _
  rw [Category.assoc, E.natural]
  exact ⟨fun he ↦ congrArg Units.val he, fun h ↦ Units.ext h⟩

omit [Fintype G] in
private theorem tuple_action (T : Over S) (g : G) (x : T ⟶ K.X) (j : I) :
    tuple E D T (action (E.inducedAction σ D b ρ) T g x) j =
      ∏ i, (Units.map (move σ T g).appTop.hom.toMonoidHom (tuple E D T x i)) ^
        b.repr (ρ g (b i)) j := by
  change E.points T (D.pointsEquiv T
    (x ≫ (CommGroupScheme.groupHom
      (D.matrix b (ρ g) (E.deckAction σ g).asHom)).hom.hom) j) = _
  rw [D.pointsEquiv_matrix, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_zpow]
  exact congrArg (fun u ↦ u ^ b.repr (ρ g (b i)) j)
    (E.deckMap_points (σ g⁻¹).asIso.hom.left (Over.w _) T (D.pointsEquiv T x i))

theorem induced_averaging [IsFinite p] (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (h : ∀ (g : G) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Z),
      x ≫ (σ g).asIso.hom.left = x → g ^ n = 1) :
    HasAveraging (E.inducedAction σ D b ρ) := by
  intro O hO R _ _ L hL
  let T := testObj hO R
  let t := testHom hO (Ideal.Quotient.mkₐ Γ(S, O) L)
  let a := E.inducedAction σ D b ρ
  have : IsAffine T.left := inferInstanceAs (IsAffine (Spec (.of R)))
  let _ := coverAction σ T
  obtain ⟨w, hw⟩ := trace_on_cover σ T n hn h
  refine ⟨unitAveraging ((Over.pullback p).map t).left.appTop.hom
    (square_on_cover (p := p) hO R L hL) (reduction K t) (action a T)
    (tuple E D T) (reduced_tuple E D t) ?_ ?_ ?_ (stable_on_cover σ t)
    (fun g i j ↦ b.repr (ρ g (b i)) j) (tuple_action E σ D b ρ T) w hw⟩
  · intro x
    change x ≫ (CommGroupScheme.groupHom (a 1).asHom).hom.hom = x
    rw [map_one, End.one_asHom]
    exact Category.comp_id _
  · intro g i x
    change x ≫ (CommGroupScheme.groupHom (a (g * i)).asHom).hom.hom = _
    rw [map_mul, End.mul_asHom, comp_groupHom_comp]
    rfl
  · intro g x hx
    change t ≫ x = 1 at hx
    change t ≫ (x ≫ (CommGroupScheme.groupHom (a g).asHom).hom.hom) = 1
    rw [← Category.assoc, hx, MonObj.one_comp]

/-- Smoothness of the full fixed subgroup, including its nonidentity components. -/
theorem induced_fixed_smooth [IsFinite p] [IsAffineHom J.X.hom] [Smooth J.X.hom]
    {W : CommGroupScheme S} (Q : PowerCoordinates K W G) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (h : ∀ (g : G) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Z),
      x ≫ (σ g).asIso.hom.left = x → g ^ n = 1) :
    Smooth (Q.fixedGroup (E.inducedAction σ D b ρ)).X.hom := by
  have := D.affine
  have := D.smooth
  exact fixedGroup_smooth Q _ (induced_averaging E σ D b ρ n hn h)

end TameInertia

theorem tameInertiaNorm : TameInertiaNormStatement.{u,v,w,e} := by
  intro k _ X Z p _ _ _ J K W _ _ _ G _ _ I _ N _ E σ D b ρ Q n hn h
  have := D.affine
  have := D.smooth
  have := D.connected
  let f : k →+* Γ(X.left, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop).hom
  have hn' : IsUnit (n : Γ(X.left, ⊤)) := by simpa only [map_natCast] using hn.map f
  exact ⟨TameInertia.neutralNorm Q _ (TameInertia.induced_averaging E σ D b ρ n hn' h)⟩

#print axioms tameInertiaNorm

end Langlands.Ngo.Hitchin
