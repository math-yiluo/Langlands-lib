import Langlands.Endoscopy.Weighted.DiscArrowFrames
import Langlands.Endoscopy.Weighted.LoopOrbitCoordinates

/-! # Evaluating a framed action in discrete coordinates -/

noncomputable section
universe u v w
open CategoryTheory
namespace Langlands.Ngo.Hitchin.DiscProduct.FramedAction

variable {Y Z T U C : Type (u+1)} [Category.{u} Y] [Category.{u} Z]
  [Category.{u} T] [Category.{u} U] [Category.{u} C]
  {r : T ⥤ U} {j : Y ⥤ Z} {A : Z} {P : U} {t : Y × T ⥤ T}
  (B : FramedAction j r A P t)
  (Δ : Y → Y → Y) (D : Y → Type u) (F : T ⥤ Type u)
  (test : ∀ Z R L : Y, (Z ≅ Δ L R) → D Z → D R → D L → Prop)

/-- A frame of a translated object is determined by a frame of the
translating object. Moving a target translation to the source lets us
test preservation of frames on the translating side. -/
structure FrameTest where
  shift : ∀ M N R L, (t.obj (R,M) ⟶ t.obj (L,N)) ≃ (t.obj (Δ L R,M) ⟶ N)
  sectionAt : ∀ Z, (A ⟶ j.obj Z) → D Z
  chart : ∀ M, (P ⟶ r.obj M) → ∀ R, D R ≃ F.obj (t.obj (R,M))
  evaluate : ∀ M N R L Z (f : P ⟶ r.obj M) (k : P ⟶ r.obj N)
    (g : A ⟶ j.obj Z) (i : Z ≅ Δ L R) (v : t.obj (R,M) ⟶ t.obj (L,N)),
    B.identify (Δ L R) M f (g ≫ j.map i.hom) ≫ r.map (shift M N R L v) = k →
      ∀ (s : D R) (l : D L), F.map v (chart M f R s) = chart N k L l ↔
        test Z R L i (sectionAt Z g) s l

variable {I : Type v} {J : Type w} (sm : I → J → J)

/-- Coordinates with the global pair, glued translating object, arrow
bijection and evaluation on frames recorded together. -/
structure FrameCoordinates where
  glue : I → Y
  pair : J → Y → T
  arrows : ∀ x y R L, DiscreteArrows sm x y (Δ L R) glue ≃ (pair x R ⟶ pair y L)
  sectionAt : ∀ z, D (glue z)
  chart : ∀ x R, D R ≃ F.obj (pair x R)
  evaluate : ∀ x y R L (p : DiscreteArrows sm x y (Δ L R) glue) (s : D R) (l : D L),
    F.map (arrows x y R L p) (chart x R s) = chart y L l ↔
      test (glue p.1.val) R L p.2 (sectionAt p.1.val) s l

/-- A covering system of coordinates presents all the objects and arrows. -/
def FrameCoordinates.presentation {Δ D F test sm} (a : FrameCoordinates (Y := Y) (T := T)
    (I := I) (J := J) Δ D F test sm)
    (cover : ∀ Q, ∃ x R, Nonempty (Q ≅ a.pair x R)) :
    Langlands.Endoscopy.Weighted.LoopPresentation T J Y I where
  pair := a.pair
  cover := cover
  move := sm
  Change z R L := a.glue z ≅ Δ L R
  arrows := a.arrows

open DiscFrames
variable {ι : Type u} {V W : ι → Type (u+1)}
  [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
  {H : ∀ i, Z ⥤ W i} {K : ∀ i, V i ⥤ W i}
  (e : Y ≌ Patches H K) (d : C ≌ StructuredArrow P r)
  {Δ D F test sm}
  {B : FramedAction (onOpen e) r A P t}
  (ℓ : Modifications H K A ≌ Discrete I) (m : C ≌ Discrete J)
  (hs : ∀ l c, sm (ℓ.functor.obj l).as (m.functor.obj c).as =
    (m.functor.obj ((act e d B).obj (l, c))).as)
  [IsGroupoid Z] [IsGroupoid U]

local notation "M₀" => fun x : J => Functor.obj (Equivalence.inverse m) (Discrete.mk x)
local notation "H₀" => fun x : J => Functor.obj (Equivalence.functor d) (M₀ x)
local notation "Z₀" => fun z : I => Functor.obj (Equivalence.inverse ℓ) (Discrete.mk z)

/-- In discrete coordinates the evaluation uses the gluing frame itself,
with the comparison from the arrow, before forgetting any isomorphisms. -/
def FrameTest.coordinates (a : FrameTest B Δ D F test) : FrameCoordinates Δ D F test sm where
  glue z := (DiscFrames.glue e A).obj (Z₀ z)
  pair x R := t.obj (R,(H₀ x).right)
  arrows x y R L := (discreteRealization e d B ℓ m sm hs x y (Δ L R)).trans
    (a.shift (H₀ x).right (H₀ y).right R L).symm
  sectionAt z := a.sectionAt _ (glueFrame e (Z₀ z)).inv
  chart x R := a.chart _ (H₀ x).hom R
  evaluate x y R L p s l := a.evaluate _ _ _ _ _ (H₀ x).hom (H₀ y).hom
    (glueFrame e (Z₀ p.1.val)).inv p.2 _
    (discrete_shift_spec e d B ℓ m sm hs x y (Δ L R)
      (a.shift (H₀ x).right (H₀ y).right R L) p) s l

end Langlands.Ngo.Hitchin.DiscProduct.FramedAction
