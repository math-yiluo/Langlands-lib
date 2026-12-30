import Langlands.Ngo.Hitchin.PicardFrameComponent
import Langlands.GroupScheme.Loop.Picard

/-! # Extending a tuple of local Picard classes by the unit -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct
open FamilyDisc DiscLoop

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

section
variable {Y : Scheme.{u}} {K : GroupScheme Y} (B : FppfTorsor K)
  {D V : Over Y} (j : V ⟶ D)

theorem discFramePoint_extend (w : D ⟶ B.X) :
    discFramePoint B j (j ≫ w) =
      toUnit (Over.mk j.left) ≫ discFramePoint B (𝟙 D) w := by
  have hu : (toUnit (Over.mk j.left)).left = j.left := by
    exact (Category.comp_id _).symm.trans (Over.w (toUnit (Over.mk j.left)))
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simp only [discFramePoint, Over.comp_left, Over.homMk_left, Category.assoc,
      pullback.lift_fst, hu]
  · exact (Over.w _).trans (Over.w _).symm

theorem framed_unit_of_extend {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
    {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {H : GroupScheme (discSpec A).left} (e : H ≅ discGroup G A)
    (P : FppfTorsor H) (w : Over.mk (𝟙 (discSpec A).left) ⟶ P.X) :
    Quotient.mk _ (framed e P (toUnit _ ≫ w)) = Loop.Picard.unit G A := by
  let Q := P.changeGroup e
  symm
  apply Quotient.sound
  refine ⟨Q.ofSection w, ?_⟩
  change (loopEquiv G A).symm 1 ≫ (Q.ofSection w).iso.hom = toUnit _ ≫ w
  rw [map_one, Q.comp_ofSection, one_smul]
end

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))
  (R : CommAlgCat.{u} k) (s : Finset X.left) (hs : ∀ x : s, IsClosed ({x.val} : Set X.left))

local notation "U₀" => away X R s hs
local notation "f₀" => Over.hom (family X (test R))

private local instance openAway : IsOpenImmersion (U₀).hom :=
  inferInstanceAs (IsOpenImmersion (f₀ ⁻¹ᵁ (marks X s hs).compl).ι)

theorem away_hom_ext {Y : Over (curve X R)} (f g : Y ⟶ U₀) : f = g := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (U₀).hom).mp
  exact (Over.w f).trans (Over.w g).symm

/-- The complement of more marks maps into the complement of fewer marks. -/
def awayShrink (t : Finset X.left) (ht : ∀ x : t, IsClosed ({x.val} : Set X.left))
    (hst : s ⊆ t) : away X R t ht ⟶ U₀ := by
  have hsub : Set.range (away X R t ht).hom ⊆ Set.range (U₀).hom := by
    change Set.range (f₀ ⁻¹ᵁ (marks X t ht).compl).ι ⊆
      Set.range (f₀ ⁻¹ᵁ (marks X s hs).compl).ι
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    intro y hy h
    exact hy (hst h)
  exact Over.homMk (IsOpenImmersion.lift _ _ hsub) (IsOpenImmersion.lift_fac _ _ _)

private theorem coordinate_centre (x : X.left) (d : Coordinate X x) :
    d.disc.toCurve (IsLocalRing.closedPoint (PowerSeries (X.left.residueField x))) = x := by
  let K := X.left.residueField x
  let g := CommRingCat.ofHom (PowerSeries.constantCoeff (R := K))
  have : IsLocalHom g.hom :=
    IsLocalHom.of_surjective _ fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩
  rw [← Spec_closedPoint (f := g)]
  change d.disc.point (IsLocalRing.closedPoint K) = x
  rw [d.centre]
  exact X.left.fromSpecResidueField_apply x (IsLocalRing.closedPoint K)

/-- The whole disc at an unmarked point lies in the complement. -/
def discAway (t : Finset X.left) (δ : ∀ x : t, Coordinate X x)
    (x : t) (hx : x.val ∉ s) : discAt X R t δ x ⟶ U₀ := by
  have hsub : Set.range (discAt X R t δ x).hom ⊆ Set.range (U₀).hom := by
    change Set.range (FamilyDisc.discMap X x R (δ x)) ⊆
      Set.range (f₀ ⁻¹ᵁ (marks X s hs).compl).ι
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    change (FamilyDisc.discMap X x R (δ x) ≫ f₀) z ∈ (marks X s hs).compl
    let _ := scalars X x
    unfold FamilyDisc.discMap
    rw [toFamily_snd, Scheme.Hom.comp_apply]
    apply ((IsLocalRing.specializes_closedPoint _).map (δ x).disc.toCurve.continuous).mem_open
      (marks X s hs).compl.isOpen
    exact (coordinate_centre X x (δ x)).symm ▸
      (show x.val ∈ (marks X s hs).compl from hx)
  exact Over.homMk (IsOpenImmersion.lift _ _ hsub) (IsOpenImmersion.lift_fac _ _ _)

variable (δ : ∀ x : X.left, Coordinate X x) {C : Over X.left}
  (a : Parameter X C (test R)) (J : CommGroupScheme C.left)
  [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

local notation "H₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "K₀" => fun x : X.left => CommRingCat.of (atPoint X x R)
local notation "d₀" => fun x : X.left => FamilyDisc.discMap X x R (δ x)
local notation "D₀" => fun x : X.left => Functor.obj (baseChange (d₀ x)) H₀

/-- The centralizer Grassmannian in a fixed local coordinate at a point. -/
abbrev localLabel (x : X.left) :=
  Grassmannian (k := K₀ x) (D₀ x) (selfTest (K₀ x))

private local instance labelFlat (x : X.left) : Flat (D₀ x).X.hom := by
  have : Flat (H₀).X.hom := inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  exact inferInstanceAs (Flat (pullback.snd (H₀).X.hom (d₀ x)))

private local instance labelLfp (x : X.left) : LocallyOfFinitePresentation (D₀ x).X.hom := by
  have : LocallyOfFinitePresentation (H₀).X.hom :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd J.X.hom a.left))
  exact inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (H₀).X.hom (d₀ x)))

/-- The class of the trivial torsor in the chosen coordinate. -/
def neutralLabel (x : X.left) : localLabel X R δ a J x := by
  exact Loop.Picard.unit (k := K₀ x) (D₀ x) (selfTest (K₀ x))

variable {J}

local notation "δ₀" => fun x : s => δ x

/-- Extend the tuple over a finite set of marks by the trivial class elsewhere. -/
def extendLabels (z : LoopPicard X R s δ₀ a J) (x : X.left) : localLabel X R δ a J x := by
  classical
  exact if h : x ∈ s then z ⟨x, h⟩ else neutralLabel X R δ a J x

theorem extendLabels_mem (z : LoopPicard X R s δ₀ a J) (x : s) :
    extendLabels X R s δ a z x = z x := by
  unfold extendLabels
  rw [dite_eq_left x.property]

theorem extendLabels_injective :
    Function.Injective (extendLabels (J := J) X R s δ a) := by
  intro z w h
  funext x
  rw [← extendLabels_mem X R s δ a z x, ← extendLabels_mem X R s δ a w x, h]

variable (B : Picard X J a)

theorem discFrameClass_of_extend (x : s) (v : discAt X R s δ₀ x ⟶ B.X) :
    discFrameClass X R s δ₀ a B x (punctureIn X R s δ₀ x ≫ v) =
      neutralLabel X R δ a J x := by
  unfold discFrameClass neutralLabel
  rw [discFramePoint_extend]
  apply framed_unit_of_extend (k := K₀ x) (A := selfTest (K₀ x)) (G := D₀ x)

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]

/-- Local classes of the puncture restrictions of a section over the open. -/
def sectionLabels (w : U₀ ⟶ B.X) : LoopPicard X R s δ₀ a J :=
  fun x => discFrameClass X R s δ₀ a B x (punctureOpen X R s δ₀ hs x ≫ w)

theorem extendLabels_shrink (w : U₀ ⟶ B.X)
    (t : Finset X.left) (ht : ∀ x : t, IsClosed ({x.val} : Set X.left))
    (hst : s ⊆ t) :
    extendLabels X R t δ a (sectionLabels X R t ht δ a B (awayShrink X R s hs t ht hst ≫ w)) =
      extendLabels X R s δ a (sectionLabels X R s hs δ a B w) := by
  classical
  funext x
  unfold extendLabels
  by_cases hx : x ∈ s
  · rw [dite_eq_left (hst hx), dite_eq_left hx]
    unfold sectionLabels
    rw [← Category.assoc]
    have e : punctureOpen X R t (fun y => δ y) ht ⟨x, hst hx⟩ ≫
        awayShrink X R s hs t ht hst = punctureOpen X R s δ₀ hs ⟨x, hx⟩ :=
      away_hom_ext X R s hs _ _
    rw [e]
    rfl
  · rw [dite_eq_right hx]
    by_cases hxt : x ∈ t
    · rw [dite_eq_left hxt]
      unfold sectionLabels
      let i : t := ⟨x, hxt⟩
      let d := fun y : t => δ y
      have e : punctureOpen X R t d ht i ≫ awayShrink X R s hs t ht hst =
          punctureIn X R t d i ≫ discAway X R s hs t d i hx :=
        away_hom_ext X R s hs _ _
      rw [← Category.assoc, e, Category.assoc]
      exact discFrameClass_of_extend X R t δ a B i _
    · rw [dite_eq_right hxt]

end Langlands.Ngo.Hitchin.DiscProduct
