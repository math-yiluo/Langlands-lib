import Langlands.Representation.Aubert.General.FaceMap
import Langlands.Representation.Aubert.General.TerminalCokernelTransport
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Face maps on retained terminal quotients -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open CategoryTheory
universe uI uG uH uV uC vC uD vD

namespace Langlands.Aubert.CutComplex
open SmoothRep

variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]

/-- Degree zero has zero incoming arrow. -/
def SignedDegrees.incoming [Preadditive C] [Linear ℂ C] (A : SignedDegrees ι C) :
    ∀ k, A.degree (k-1) ⟶ A.degree k
  | 0 => 0
  | k + 1 => A.diff k

/-- Signed degrees of smooth functors together with the specified actual quotients
by the incoming images. -/
structure SignedQuotients (ι : Type uI) [LinearOrder ι] [Fintype ι]
    (C : Type uC) [Category.{vC} C] (G : Type uG) [Group G] [TopologicalSpace G]
    extends SignedDegrees ι (C ⥤ SmoothRep.{0,uG,uV} ℂ G) where
  quotient : ℕ → C ⥤ SmoothRep.{0,uG,uV} ℂ G
  π : ∀ k, degree k ⟶ quotient k
  surj : ∀ k X, Function.Surjective (hom ((π k).app X))
  range_eq_ker : ∀ k X, LinearMap.range (hom ((toSignedDegrees.incoming k).app X)).toLinearMap =
    LinearMap.ker (hom ((π k).app X)).toLinearMap

namespace SignedQuotients
variable (A : SignedQuotients.{uI,uG,uV,uC,vC} ι C G)
  (B : SignedQuotients.{uI,uG,uV,uC,vC} κ C G)

theorem diff_π (k : ℕ) : A.diff k ≫ A.π (k+1) = 0 := by
  apply NatTrans.ext
  funext X
  apply hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  exact LinearMap.mem_ker.mp ((A.range_eq_ker (k+1) X).le ⟨x, rfl⟩)

private theorem factor {V W Y : SmoothRep.{0,uG,uV} ℂ G} (p : V ⟶ W) (g : V ⟶ Y)
    (hs : Function.Surjective (hom p))
    (hk : LinearMap.ker (hom p).toLinearMap ≤ LinearMap.ker (hom g).toLinearMap) :
    ∃ l : W ⟶ Y, p ≫ l = g := by
  let L := ((hom p).toLinearMap.liftOfSurjective hs) ⟨(hom g).toLinearMap, hk⟩
  have hL (v : V) : L (hom p v) = hom g v := LinearMap.equivOfSurjective_apply hs hk
  refine ⟨ofHom { toLinearMap := L, isIntertwining' := ?_ }, ?_⟩
  · intro b
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hs w
    change L (W.representation b (hom p v)) = Y.representation b (L (hom p v))
    rw [← (hom p).isIntertwining, hL, hL, (hom g).isIntertwining]
  · apply hom_ext'
    apply Representation.IntertwiningMap.ext
    exact LinearMap.ext hL

theorem exists_desc (k : ℕ) {Z : C ⥤ SmoothRep.{0,uG,uV} ℂ G} (f : A.degree k ⟶ Z)
    (hf : A.incoming k ≫ f = 0) : ∃ g : A.quotient k ⟶ Z, A.π k ≫ g = f := by
  have h (X : C) : ∃ g : (A.quotient k).obj X ⟶ Z.obj X, (A.π k).app X ≫ g = f.app X := by
    apply factor _ _ (A.surj k X)
    rw [← A.range_eq_ker]
    rintro _ ⟨x, rfl⟩
    exact congrArg (fun p => hom p x) (NatTrans.congr_app hf X)
  choose g hg using h
  refine ⟨{ app := g, naturality := ?_ }, NatTrans.ext (funext hg)⟩
  intro X Y u
  have : Epi ((A.π k).app X) := (SmoothRep.epi_iff_surjective _).mpr (A.surj k X)
  apply (cancel_epi ((A.π k).app X)).mp
  rw [← Category.assoc, ← (A.π k).naturality, Category.assoc, hg, ← Category.assoc,
    hg, f.naturality]

variable (e : ι ↪ κ) (a : ∀ s, A.term s ⟶ B.term (face e s))
  (ha : ∀ {s t : Finset ι} (hst : s ⊆ t), A.edge hst ≫ a t = a s ≫ B.edge (face_mono e hst))

include ha in
private theorem kills_incoming (k : ℕ) :
    A.incoming k ≫ A.faceMap B.toSignedDegrees e a k ≫
      B.π (Fintype.card κ - Fintype.card ι + k) = 0 := by
  cases k with
  | zero => change (0 : A.degree 0 ⟶ A.degree 0) ≫ _ = 0; rw [Limits.zero_comp]
  | succ k =>
    change A.diff k ≫ _ ≫ _ = 0
    erw [← Category.assoc, A.diff_faceMap B.toSignedDegrees e a ha, Category.assoc,
      B.diff_π, Limits.comp_zero]

/-- Natural map on the quotients, characterized by its action on representatives. -/
def faceDesc (k : ℕ) : A.quotient k ⟶ B.quotient (Fintype.card κ - Fintype.card ι + k) :=
  (A.exists_desc k _ (A.kills_incoming B e a ha k)).choose

theorem π_faceDesc (k : ℕ) : A.π k ≫ A.faceDesc B e a ha k =
    A.faceMap B.toSignedDegrees e a k ≫ B.π (Fintype.card κ - Fintype.card ι + k) :=
  (A.exists_desc k _ (A.kills_incoming B e a ha k)).choose_spec

theorem inc_π_faceDesc {k : ℕ} (s : {s : Finset ι // s.card = k}) :
    A.inc s ≫ A.π k ≫ A.faceDesc B e a ha k =
      faceSign e s.val • (a s.val ≫ B.inc (faceIndex e s) ≫ B.π (Fintype.card κ - Fintype.card ι + k)) := by
  erw [π_faceDesc, ← Category.assoc, SignedDegrees.inc_faceMap, Linear.smul_comp, Category.assoc]

/-- Restrict the source of all functors, for instance along a Jacquet functor. -/
def pre (T : D ⥤ C) : SignedQuotients.{uI,uG,uV,uD,vD} ι D G := by
  let W := (Functor.whiskeringLeft D C (SmoothRep.{0,uG,uV} ℂ G)).obj T
  letI : W.Linear ℂ := ⟨fun _ _ => rfl⟩
  exact {
    toSignedDegrees := A.toSignedDegrees.map W
    quotient := fun k => T ⋙ A.quotient k
    π := fun k => Functor.whiskerLeft T (A.π k)
    surj := fun k X => A.surj k (T.obj X)
    range_eq_ker := by
      intro k X
      cases k <;> exact A.range_eq_ker _ (T.obj X) }

/-- Apply an exact additive linear functor to the entire presentation. -/
def post (J : SmoothRep.{0,uG,uV} ℂ G ⥤ SmoothRep.{0,uH,uV} ℂ H) [J.Additive] [J.Linear ℂ]
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J) :
    SignedQuotients.{uI,uH,uV,uC,vC} ι C H := by
  let W := (Functor.whiskeringRight C (SmoothRep.{0,uG,uV} ℂ G)
    (SmoothRep.{0,uH,uV} ℂ H)).obj J
  letI : W.Linear ℂ := ⟨fun f r => NatTrans.ext (funext fun X => J.map_smul r (f.app X))⟩
  refine {
    toSignedDegrees := A.toSignedDegrees.map W
    quotient := fun k => A.quotient k ⋙ J
    π := fun k => Functor.whiskerRight (A.π k) J
    surj := fun k X => Derivative.LevelCalculus.map_surjective_of_exact hJ _ (A.surj k X)
    range_eq_ker := ?_ }
  intro k X
  have he := ExactSmoothTransport.map_range_eq_ker J hJ ((A.incoming k).app X)
    ((A.π k).app X) (A.range_eq_ker k X) (A.surj k X)
  cases k with
  | zero =>
    change LinearMap.range (hom (J.map (0 : (A.degree 0).obj X ⟶ (A.degree 0).obj X))).toLinearMap = _ at he
    rw [J.map_zero] at he
    exact he
  | succ k => exact he

end SignedQuotients
end Langlands.Aubert.CutComplex
