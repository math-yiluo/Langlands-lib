import Langlands.Endoscopy.Weighted.LeadingCombination

/-! # Nested rational parabolics and the projection of face heights -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open ActionOrbital
open Classical
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v : ToralPoint D ℚ} {d : ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P}
  {Z : ToralPoint D (AlgebraicClosure k)} {o : Y.LeadingInput d Z}
  {u : Transport T k} {w₀ : ToralPoint D ℚ} {H : Inherited.Centralized o u w₀}
  {f : LeadingFan t S u e}

private local instance pt {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance ms {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    MeasurableSpace (rationalPoints G) := borel _
private local instance tg {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G
private local instance qm {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (K : Subgroup (rationalPoints G)) :
    MeasurableSpace (LeftQuotient K) := borel _

/-- **Nested rational parabolics** (Waldspurger 2009, §6.9, (15)–(16), and the heights of
Arthur 1988 §1). Let `J₁ : Y.Parabolic T₁ q₁` and `J₂ : Y.Parabolic T₂ q₂` be rational
parabolics of the same inherited data, with Levi roots `T₁ ⊆ T₂` and parabolic roots
`q₁ ⊆ q₂`, and let the inner product of `V` be invariant (`t.Invariant e`). Then the rational
points of the parabolic of `J₁` lie in those of `J₂`, and the height of `J₂` is the orthogonal
projection of the height of `J₁` onto the flat of `T₂`. -/
def NestedParabolicStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T₁ T₂ q₁ q₂ : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k} {v₀ : ToralPoint D ℚ}
    {Y : Inherited t S W v₀ e P} (J₁ : Y.Parabolic T₁ q₁) (J₂ : Y.Parabolic T₂ q₂),
    t.Invariant e → T₁ ⊆ T₂ → q₁ ⊆ q₂ →
      (rationalPoints.map J₁.Q.p).range ≤ (rationalPoints.map J₂.Q.p).range ∧
      ∀ g, J₂.heightVector g = (t.flat e T₂).orthogonalProjectionOnto (J₁.heightVector g : V)

/-- The projections and invariances of the faces of a leading fan, over two fields: the
hypothesis `hproj` of `leadingBlock_of_faces`. -/
def FaceProjectionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
    {Z : ToralPoint D (AlgebraicClosure k)} {o : Y.LeadingInput d Z} {o' : Y'.LeadingInput d Z}
    {u : Transport T k} {w₀ : ToralPoint D ℚ}
    {H : Inherited.Centralized o u w₀} {H' : Inherited.Centralized o' u w₀}
    {f : LeadingFan t S u e}, u.Invariant e → u.Admissible w₀ 0 →
    ∀ (C : f.Charts H) (C' : f.Charts H') {J : Residual t v}
      (U : Y.At J) (U' : Y'.At J) (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G)
      (l₀ : rationalPoints Y.M.G) (l₀' : rationalPoints Y'.M.G) (Q hQ L hd),
      Nonempty (C.FaceProjection C' U U' n n' l₀ l₀' Q hQ L hd)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem map_comp_apply' {G H K : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (g : H ⟶ K) (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

omit [FiniteDimensional ℝ V] in
/-- The Levi and unipotent parts of a rational parabolic lie in its rational points. -/
theorem Inherited.Parabolic.mem_range {T₁ q₁ : Set D.I} (J : Y.Parabolic T₁ q₁)
    (l : rationalPoints J.L.G) (b : rationalPoints J.U) :
    rationalPoints.map J.l l * J.unipotent b ∈ (rationalPoints.map J.Q.p).range := by
  refine ⟨rationalPoints.map J.Q.l l * rationalPoints.map J.u b, ?_⟩
  rw [map_mul, ← map_comp_apply', ← map_comp_apply', J.Q.inclusion]

namespace LeadingFan

/-- The factor of a face is left invariant under the rational points of the centralizer
parabolic of the face. -/
theorem Pair.offsetFactor_map_mul (hInv : HeightDifferenceInvariantStatement.{u})
    {C₀ : CentralizerChambers Y.base.model H.H.base.model H.j Y.i H.H.i f.r f.R₀ f.b f.a}
    {Q : Finset (t.flat e ∅)} (Dq : f.Pair H C₀ Q) (K : Subgroup (rationalPoints Y.C.G))
    (l₀ : rationalPoints Y.M.G) (s : rationalPoints Y.C.G) :
    ∀ (c : rationalPoints Dq.Hq.Q.P) (g : rationalPoints H.H.C.G),
      C₀.offsetFactor Q K l₀ s (rationalPoints.map Dq.Hq.Q.p c * g) = C₀.offsetFactor Q K l₀ s g := by
  have h := fun c g => Dq.facePair.offsetFactor_map_mul C₀ hInv H.H.C.redG K l₀ s c g
  change ∀ (c : rationalPoints Dq.pair.Q'.P) (g : rationalPoints H.H.C.G),
    C₀.offsetFactor Q K l₀ s (rationalPoints.map Dq.pair.Q'.p c * g) =
      C₀.offsetFactor Q K l₀ s g at h
  rw [Dq.centralizer] at h
  exact h

end LeadingFan

/-- `NestedParabolicStatement` over both fields and `HeightDifferenceInvariantStatement` give
the projections and invariances of all faces. -/
theorem faceProjection_of_nested (hN : NestedParabolicStatement.{i,x,y,r,u,w})
    (hN' : NestedParabolicStatement.{i,x,y,r,u',w})
    (hInv : HeightDifferenceInvariantStatement.{u}) (hInv' : HeightDifferenceInvariantStatement.{u'}) :
    FaceProjectionStatement.{i,x,y,r,u,u',w} := by
  intro D I R S T k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N _ _
    Y Y' Z o o' u w₀ H H' f hu _ C C' J U U' n n' l₀ l₀' Q hQ L hd
  obtain ⟨hTl, hql⟩ := f.sub Q hQ L hd
  have hN₁ := hN (C.J Q L hd) (C.face Q hQ).Hq hu hTl hql
  have hN₂ := hN' (C'.J Q L hd) (C'.face Q hQ).Hq hu hTl hql
  refine ⟨{ p := fun x => (u.flat e (f.Tg Q ∩ T)).orthogonalProjectionOnto (x : V),
             left := hN₁.2,
             right := hN₂.2,
             invariant := ?_,
             invariant' := ?_ }⟩
  · intro l b x
    obtain ⟨c, hc⟩ := hN₁.1 ((C.J Q L hd).mem_range l b)
    rw [← hc]
    exact (C.face Q hQ).offsetFactor_map_mul hInv U.compact.K l₀ n c x
  · intro l b x
    obtain ⟨c, hc⟩ := hN₂.1 ((C'.J Q L hd).mem_range l b)
    rw [← hc]
    exact (C'.face Q hQ).offsetFactor_map_mul hInv' U'.compact.K l₀' n' c x

end Langlands.Endoscopy.Weighted.Facet
