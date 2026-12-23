import Langlands.Endoscopy.Weighted.LeadingFixedBlock
import Langlands.Endoscopy.Weighted.LeadingHeightMotion
import Langlands.Endoscopy.Weighted.LeadingLeviOrbit

/-! # From face comparisons at a fixed test to the position identity -/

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

private theorem maxApartment {C : Chart R P} (b : C.Base v₀) : C.MaxApartment := by
  obtain ⟨T,ha,a,hm,hc,_⟩ := b.special
  exact ⟨T,ha,a,hm,hc⟩

namespace LeadingFan.Charts

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {Y' : Inherited t S W v₀ e P'}
  {o' : Y'.LeadingInput d Z} {H' : Inherited.Centralized o' u w₀}

/-- Common projection to the height of a face and invariance of its two
offset factors under the parabolics of the descent section. -/
structure FaceProjection (C : f.Charts H) (C' : f.Charts H') {J : Residual t v}
    (U : Y.At J) (U' : Y'.At J) (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G)
    (l₀ : rationalPoints Y.M.G) (l₀' : rationalPoints Y'.M.G)
    (Q : Finset (t.flat e ∅)) (hQ : Q ∈ faces f.r f.b) (L : Submodule ℝ (t.flat e ∅))
    (hd : dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0) where
  p : u.flat e (f.Tl Q L) → u.flat e (f.Tg Q ∩ T)
  left : ∀ x, (C.face Q hQ).Hq.heightVector x = p ((C.J Q L hd).heightVector x)
  right : ∀ x, (C'.face Q hQ).Hq.heightVector x = p ((C'.J Q L hd).heightVector x)
  invariant : ∀ l b x, C.C.offsetFactor Q U.compact.K l₀ n
      (rationalPoints.map (C.J Q L hd).l l * (C.J Q L hd).unipotent b * x) =
    C.C.offsetFactor Q U.compact.K l₀ n x
  invariant' : ∀ l b x, C'.C.offsetFactor Q U'.compact.K l₀' n'
      (rationalPoints.map (C'.J Q L hd).l l * (C'.J Q L hd).unipotent b * x) =
    C'.C.offsetFactor Q U'.compact.K l₀' n' x

end LeadingFan.Charts

/-- A common block at a position from the two height calculations, the
common chamber data and the face comparisons with prescribed test. -/
theorem leadingBlock_of_faces
    (hS : SplittingAtZeroStatement.{w})
    (hInv : HeightDifferenceInvariantStatement.{u})
    (hInv' : HeightDifferenceInvariantStatement.{u'})
    (hCh : LeadingChambersStatement.{i,x,y,r,u,u',w})
    (hMotion : LeadingHeightMotionStatement.{i,x,y,r,u,u',w})
    (hproj : ∀ {D : BasedDatum.{i,x,y}} {I R S T : Set D.I} {k : Type r} [Field k] [Finite k]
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
        Nonempty (C.FaceProjection C' U U' n n' l₀ l₀' Q hQ L hd))
    (hface :
      ∀ {D : BasedDatum.{i,x,y}} {I R S : Set D.I} {k : Type r} [Field k] [Finite k]
        {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
        {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
        {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
        {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
        {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
        {v₀ v : ToralPoint D ℚ} {d : ℚ} {N : ℕ},
        WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
        t.Invariant e → t.Admissible v₀ 0 → t.Admissible v d → Finite (t.grade v d) →
      ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
        {Z : ToralPoint D (AlgebraicClosure k)}, ∀ h : remainingRoots R Z ⊂ R,
      ∀ (o : Y.LeadingInput d Z) (o' : Y'.LeadingInput d Z), Y.M.PairedTransporters Y'.M o.g o'.g →
      ∀ {J : Residual t v} (U : Y.At J) (U' : Y'.At J),
      ∀ {u : Transport (remainingRoots R Z) k} {w₀ : ToralPoint D ℚ}
        {H : Inherited.Centralized o u w₀} {H' : Inherited.Centralized o' u w₀}
        {s : Transport R k} {g : GeometricLie.Points (SeparableClosure F) Y.M.G}
        {g' : GeometricLie.Points (SeparableClosure F') Y'.M.G},
        u.Invariant e → u.Admissible w₀ 0 → Y.M.PairedTransporters Y'.M g g' → s.Restricts u h.1 →
        H.H.M.PairedTransporters H'.H.M H.h H'.h →
        (∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S) →
        H.Aligned h.1 s g → H'.Aligned h.1 s g' →
        H.H.M.RegularIn (remainingRoots R Z) H.y → H'.H.M.RegularIn (remainingRoots R Z) H'.y →
      ∀ {w : ToralPoint D ℚ} {JH : Residual u w} (D₀ : H.H.At JH) (D₀' : H'.H.At JH)
        (n : rationalPoints Y.C.G) (n' : rationalPoints Y'.C.G) (ψ : u.grade w d → ℂ),
        s.Admissible w d → ∀ (hw : u.Admissible w d) (hf : Finite (u.grade w d)),
        Y.C.CarriesTo (g ≫ Y.i.hom.hom) v w n → Y'.C.CarriesTo (g' ≫ Y'.i.hom.hom) v w n' →
      ∀ (l₀ : rationalPoints Y.M.G) (l₀' : rationalPoints Y'.M.G),
        (∀ (w' : ToralPoint D ℚ), u.Admissible w' d →
          ∀ (m : rationalPoints H.H.C.G) (m' : rationalPoints H'.H.C.G),
            H.H.C.Carries w w' m → H'.H.C.Carries w w' m' →
            ∃ (v' : ToralPoint D ℚ) (c : t.flat e S) (b₀ : t.flat e R), t.Admissible v' d ∧
              HeightMotion (C := Y.C) (M := Y.M) Y.i l₀ (rationalPoints.map H.j m * n) v v' c b₀ ∧
              HeightMotion (C := Y'.C) (M := Y'.M) Y'.i l₀' (rationalPoints.map H'.j m' * n')
                v v' c b₀) →
      ∀ (f : LeadingFan t S u e) (C : f.Charts H) (C' : f.Charts H')
        (Q : Finset (t.flat e ∅)) (hQ : Q ∈ faces f.r f.b) (L : Submodule ℝ (t.flat e ∅))
        (hd : dDescent f.b (centralSpace (leviRoots f.r Q)) f.aH L ≠ 0)
        (p : u.flat e (f.Tl Q L) → u.flat e (f.Tg Q ∩ remainingRoots R Z)),
        (∀ x, (C.face Q hQ).Hq.heightVector x = p ((C.J Q L hd).heightVector x)) →
        (∀ x, (C'.face Q hQ).Hq.heightVector x = p ((C'.J Q L hd).heightVector x)) →
      ∀ (hL : (C.J Q L hd).centralizer H.y ≤ (rationalPoints.map (C.J Q L hd).j).range)
        (hL' : (C'.J Q L hd).centralizer H'.y ≤ (rationalPoints.map (C'.J Q L hd).j).range)
        (hΦ : ∀ l b x, C.C.offsetFactor Q U.compact.K l₀ n
            (rationalPoints.map (C.J Q L hd).l l * (C.J Q L hd).unipotent b * x) =
          C.C.offsetFactor Q U.compact.K l₀ n x)
        (hΦ' : ∀ l b x, C'.C.offsetFactor Q U'.compact.K l₀' n'
            (rationalPoints.map (C'.J Q L hd).l l * (C'.J Q L hd).unipotent b * x) =
          C'.C.offsetFactor Q U'.compact.K l₀' n' x),
        Integrable ((C.J Q L hd).faceIntegrand H.y H.stabilizes hL D₀ ψ (C.C.offsetFactor Q U.compact.K l₀ n) hΦ)
          H.measure.ν →
        Integrable ((C'.J Q L hd).faceIntegrand H'.y H'.stabilizes hL' D₀' ψ
          (C'.C.offsetFactor Q U'.compact.K l₀' n') hΦ') H'.measure.ν →
      ∀ (_ : OrbitMeasure (C.J Q L hd).model ((C.J Q L hd).point H.y))
        (_ : OrbitMeasure (C'.J Q L hd).model ((C'.J Q L hd).point H'.y))
        (du : Measure (rationalPoints (C.J Q L hd).U)) (du' : Measure (rationalPoints (C'.J Q L hd).U)),
        du.IsHaarMeasure → du'.IsHaarMeasure →
        H.CommonAt H' hw hf ψ
          ((C.J Q L hd).orbitIntegral H.y H.stabilizes hL H.measure D₀ ψ
            (C.C.offsetFactor Q U.compact.K l₀ n) hΦ)
          ((C'.J Q L hd).orbitIntegral H'.y H'.stabilizes hL' H'.measure D₀' ψ
            (C'.C.offsetFactor Q U'.compact.K l₀' n') hΦ')) :
    LeadingBlockStatement.{i,x,y,r,u,u',w} := by
  intro D I R S k _ _ F _ _ _ _ F' _ _ _ _ A B P A' B' P' V _ _ _ e W t v₀ v d N
    hp hr he hbase hv hf Y Y' Z h o o' hpair J U U' u w₀ H H' s g g'
    hu hw₀ hg hs hh hweyl M M' w JH D₀ D₀' n n' ψ hsw hw hfw hn hn' hi hi'
  obtain ⟨f, ⟨C⟩, ⟨C'⟩⟩ := hCh hp hr he hbase h o o' hpair hu hw₀ hg hs hh hweyl M M'
  obtain ⟨l₀,l₀',hm⟩ := hMotion hp hr W t Y.words Y'.words Y.realizes Y'.realizes Y.sub
    Y.i Y'.i Y.levi Y'.levi g g' hg s M.realizes M'.realizes (maxApartment Y.base)
    (maxApartment Y'.base) M.levi_apartment M'.levi_apartment h.1 u hs H.j H'.j M.restricts
    M'.restricts (maxApartment H.H.base) (maxApartment H'.H.base) H.H.realizes H'.H.realizes
    e he v w d hv hsw n n' hn hn'
  let E := fun Q hQ L hd => (hproj hp hr hu hw₀ C C' U U' n n' l₀ l₀' Q hQ L hd).some
  let hL := fun Q (_ : Q ∈ faces f.r f.b) L hd => (C.J Q L hd).centralizer_le H.y H.stabilizes
  let hL' := fun Q (_ : Q ∈ faces f.r f.b) L hd => (C'.J Q L hd).centralizer_le H'.y H'.stabilizes
  let hΦ := fun Q hQ L hd => (E Q hQ L hd).invariant
  let hΦ' := fun Q hQ L hd => (E Q hQ L hd).invariant'
  rw [C.positionValue_eq_sum U n l₀ D₀ ψ hL hΦ M hS hInv hi,
    C'.positionValue_eq_sum U' n' l₀' D₀' ψ hL' hΦ' M' hS hInv' hi']
  apply Inherited.Centralized.CommonAt.exists_block (hw := hw) (hf := hfw) (ψ := ψ)
  apply Inherited.Centralized.CommonAt.sumFaces D₀ D₀' f
  intro Q hQ L hd
  obtain ⟨mL,_⟩ := (C.J Q L hd).exists_orbitMeasure H.y H.stabilizes H.measure
  obtain ⟨mL',_⟩ := (C'.J Q L hd).exists_orbitMeasure H'.y H'.stabilizes H'.measure
  obtain ⟨du,hdu⟩ := (C.J Q L hd).exists_unipotentHaar
  obtain ⟨du',hdu'⟩ := (C'.J Q L hd).exists_unipotentHaar
  exact hface hp hr he hbase hv hf h o o' hpair U U' hu hw₀ hg hs hh hweyl M M'
    H.regular_y H'.regular_y D₀ D₀' n n' ψ hsw hw hfw hn hn' l₀ l₀' hm f C C' Q hQ L hd
    (E Q hQ L hd).p (E Q hQ L hd).left (E Q hQ L hd).right
    (hL Q hQ L hd) (hL' Q hQ L hd) (hΦ Q hQ L hd) (hΦ' Q hQ L hd)
    ((C.face Q hQ).integrable_offset U hInv l₀ n D₀ ψ _ (hL Q hQ L hd) (hΦ Q hQ L hd))
    ((C'.face Q hQ).integrable_offset U' hInv' l₀' n' D₀' ψ _ (hL' Q hQ L hd) (hΦ' Q hQ L hd))
    mL mL' du du' hdu hdu'

end Langlands.Endoscopy.Weighted.Facet
