import Langlands.Ngo.Nonstandard.DerivedStratum
import Langlands.Ngo.Nonstandard.SupportConcentration
import Langlands.Geometry.Perverse.IntegralSupportProof

/-! # Orthogonality after a common shift of local pullback -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ProEtale
open scoped CategoryTheory.Obj ZeroObject

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived restrictionAdditive

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Y : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
    [TopologicalSpace.NoetherianSpace Y] {h : HasMiddleCut ℓ X 0} {C A : Db ℓ X}
    {g : Y ⟶ X} {k : ℤ}

/-- Test the common shift on the simple constituents of the given complex.
The boundary condition is only tested for opens meeting the support. -/
def HasShiftedBoundary (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (g : Y ⟶ X) (k : ℤ) : Prop :=
  ∀ (T : Heart ℓ X) [Simple T],
    (∃ n, Nonempty (Retract T ((perverseCohomology ℓ X h n).obj C))) →
    ∀ U : X.Opens, (closedSupport ℓ T.obj ∩ (U : Set X)).Nonempty →
      IsCleanColumn ((heart ℓ Y).ι ⋙ pull ℓ (g ⁻¹ᵁ U).ι) (((pull ℓ g).obj T.obj)⟦k⟧)

namespace HasShiftedBoundary

private theorem simple_meets_top (T : Heart ℓ X) [Simple T] :
    (closedSupport ℓ T.obj ∩ ((⊤ : X.Opens) : Set X)).Nonempty := by
  by_contra hn
  apply Simple.not_isZero T
  rw [isZero_heart_iff, isZero_iff_stalks]
  intro x m
  by_contra hxm
  exact hn ⟨x, subset_closure ⟨m, hxm⟩, trivial⟩

/-- Shifted pullback of any split summand of a perverse degree. -/
theorem clean [HasFiniteBiproducts (Heart ℓ Y)] (test : HasShiftedBoundary h C g k)
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (e : Retract C A) {n : ℤ} {B : Heart ℓ X}
    (s : Retract B ((perverseCohomology ℓ X h n).obj C)) (U : X.Opens)
    (meets : ∀ (T : Heart ℓ X) [Simple T], Retract T B →
      (closedSupport ℓ T.obj ∩ (U : Set X)).Nonempty) :
    IsCleanColumn ((heart ℓ Y).ι ⋙ pull ℓ (g ⁻¹ᵁ U).ι) (((pull ℓ g).obj B.obj)⟦k⟧) := by
  let : Abelian (Heart ℓ X) := (middleTStructure ℓ X h).abelianHeartFullSubcategory
  let G := (heart ℓ X).ι ⋙ pull ℓ g ⋙ shiftFunctor (Db ℓ Y) k
  have : (heart ℓ X).ι.Additive := by constructor; intro _ _ _ _; rfl
  have : (pull ℓ g).Additive := by unfold pull; infer_instance
  have : G.Additive := by unfold G; infer_instance
  have split := (splitSubobjects_of_degrees len degrees e n).of_mono s.i
  exact IsCleanColumn.of_simples len G split fun T _ r =>
    test T ⟨n, ⟨r.trans s⟩⟩ U (meets T r)

/-- Pullback before shifting is concentrated in perverse degree `k`. -/
theorem degree [HasFiniteBiproducts (Heart ℓ Y)] (test : HasShiftedBoundary h C g k)
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (e : Retract C A) (n : ℤ) :
    let L := (pull ℓ g).obj ((perverseCohomology ℓ X h n).obj C).obj
    le ℓ Y k L ∧ ge ℓ Y k L := by
  intro L
  obtain ⟨K, -, ⟨i⟩⟩ := test.clean len degrees e (n := n) (Retract.refl _) ⊤
    (fun T _ _ => simple_meets_top T)
  let e' : K.obj⟦-k⟧ ≅ L := (shiftFunctor (Db ℓ Y) (-k)).mapIso i ≪≫
    (shiftEquiv (Db ℓ Y) k).unitIso.symm.app L
  exact ⟨(le ℓ Y k).prop_of_iso e' (le_shift ℓ Y 0 (-k) k (by omega) K.obj K.property.1),
    (ge ℓ Y k).prop_of_iso e' (ge_shift ℓ Y 0 (-k) k (by omega) K.obj K.property.2)⟩

omit [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] in
private theorem vanish {U : Scheme.{u}} [TopologicalSpace.NoetherianSpace U] (j : U ⟶ Y) {B : Heart ℓ X}
    (disj : ∀ y : U, g (j y) ∉ closedSupport ℓ B.obj) :
    IsZero ((pull ℓ j).obj (((pull ℓ g).obj B.obj)⟦k⟧)) := by
  have hz : IsZero ((pull ℓ j).obj ((pull ℓ g).obj B.obj)) := by
    rw [isZero_iff_stalks]
    intro y m
    apply (stalkZero_pull_iff ℓ j _ y m).mp
    apply (stalkZero_pull_iff ℓ g B.obj (j y) m).mp
    by_contra hn
    exact disj y (subset_closure ⟨m, hn⟩)
  exact ((shiftFunctor (Db ℓ U) k).map_isZero hz).of_iso
    (((pull ℓ j).commShiftIso k).app _)

/-- If one support meets the complement of the other, both Hom groups vanish. -/
theorem separated [HasFiniteBiproducts (Heart ℓ Y)] (test : HasShiftedBoundary h C g k)
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (e : Retract C A) {Z W : Set X} {B D : ℤ → Heart ℓ X}
    {s : ∀ n, Retract (B n) ((perverseCohomology ℓ X h n).obj C)}
    {t : ∀ n, Retract (D n) ((perverseCohomology ℓ X h n).obj C)}
    (hs : IsSupportSummand h C Z B s) (ht : IsSupportSummand h C W D t)
    (closed : IsClosed W) (hne : ¬ Z ⊆ W) (m n : ℤ) :
    let L := (pull ℓ g).obj (B m).obj
    let R := (pull ℓ g).obj (D n).obj
    (∀ f : L ⟶ R, f = 0) ∧ (∀ f : R ⟶ L, f = 0) := by
  intro L R
  let U : X.Opens := ⟨Wᶜ, closed.isOpen_compl⟩
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hne
  obtain ⟨K, hn, ⟨i⟩⟩ := test.clean len degrees e (s m) U (by
    intro T _ r
    rw [(hs m).of_mono r.i]
    exact ⟨x, hx, hx'⟩)
  obtain ⟨Q, -, ⟨j⟩⟩ := test.clean len degrees e (t n) ⊤ (fun T _ _ => simple_meets_top T)
  let J := pull ℓ (g ⁻¹ᵁ U).ι
  have hz : IsZero (J.obj (R⟦k⟧)) := vanish (g := g) (B := D n) (g ⁻¹ᵁ U).ι fun y hmem =>
    y.property (ht.closedSupport_subset len degrees e closed n hmem)
  obtain ⟨h₁, h₂⟩ := hn Q (hz.of_iso (J.mapIso j))
  let F := shiftFunctor (Db ℓ Y) k
  constructor
  · intro f
    apply F.map_eq_zero_iff.mp
    rw [← cancel_epi i.hom, ← cancel_mono j.inv, comp_zero, zero_comp]
    exact congrArg (fun a : K ⟶ Q => a.hom) (h₂ (ObjectProperty.homMk _))
  · intro f
    apply F.map_eq_zero_iff.mp
    rw [← cancel_epi j.hom, ← cancel_mono i.inv, comp_zero, zero_comp]
    exact congrArg (fun a : Q ⟶ K => a.hom) (h₁ (ObjectProperty.homMk _))

/-- All distinct labels in the ambient partition are orthogonal after pullback. -/
theorem orthogonal [HasFiniteBiproducts (Heart ℓ Y)] (test : HasShiftedBoundary h C g k)
    (len : LengthInduction (Heart ℓ X)) (degrees : SplitPerverseDegrees ℓ h A)
    (e : Retract C A) {F : allSupports h C → ℤ → Heart ℓ X}
    {s : ∀ t n, Retract (F t n) ((perverseCohomology ℓ X h n).obj C)}
    (hs : ∀ t, IsSupportSummand h C t.val (F t) (s t))
    (t w : allSupports h C) (hne : t ≠ w) (m n : ℤ)
    (f : (pull ℓ g).obj (F t m).obj ⟶ (pull ℓ g).obj (F w n).obj) : f = 0 := by
  have closed (v : allSupports h C) : IsClosed v.val := by
    obtain ⟨_, T, _, he⟩ := v.property.1
    exact he ▸ (show IsClosed (closedSupport ℓ T.obj) from isClosed_closure)
  by_cases htw : t.val ⊆ w.val
  · have hwt : ¬ w.val ⊆ t.val := fun hw => hne (Subtype.ext (Set.Subset.antisymm htw hw))
    exact (test.separated len degrees e (hs w) (hs t) (closed t) hwt n m).2 f
  · exact (test.separated len degrees e (hs t) (hs w) (closed w) htw m n).1 f

end HasShiftedBoundary
end Langlands.Ngo.Nonstandard
