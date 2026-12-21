import Langlands.Endoscopy.CoTempered.SummandPair
import Langlands.Representation.Aubert.Twisted.ExchangedSupports

/-! # Endomorphisms through a comparison with a signed full-group functor -/

noncomputable section
set_option maxHeartbeats 1100000

namespace Langlands.Endoscopy.CoTempered.AubertModel
open _root_.CategoryTheory Langlands.Aubert.Twisted

universe g r s h
variable {G : Type g} [Group G] [TopologicalSpace G]
  {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {A : ρ.IntertwiningMap ρ}
  {σ : Representation ℂ G W} {R : σ.IntertwiningMap σ}
  (M : AubertModel.{g,r,h} ρ A σ R) (hs : IsSmooth σ)
  (F : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,s} ℂ G)

local notation "X" => F.obj (SmoothRep.of σ hs)

/-- Identify the restriction of the full terminal model with the connected dual of
`M.tempered`, naturally on endomorphisms of the original full induction. -/
structure TerminalComparison where
  ident : Representation.Equiv ((X).representation.comp M.restrict) (M.D.obj M.tempered).obj.representation
  natural : ∀ (f : σ.IntertwiningMap σ) (x : X),
    ident (SmoothRep.hom (F.map (SmoothRep.ofHom (A := SmoothRep.of σ hs)
      (B := SmoothRep.of σ hs) f)) x) =
      SmoothRep.hom (M.D.map (restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem
        M.temperedSmooth M.temperedMem f)).hom (ident x)

namespace TerminalComparison
variable {M hs F} (L : M.TerminalComparison hs F)

/-- The comparison on the restriction, using precisely the isomorphism of the operator model. -/
def comparison : Representation.Equiv ((X).representation.comp M.restrict) (ρ.comp M.restrict) :=
  L.ident.trans (SmoothRep.equivOfIso (M.Q.ι.mapIso M.ι))

variable (F hs) in
/-- An endomorphism on the full terminal model. -/
def image
    (f : σ.IntertwiningMap σ) : (X).representation.IntertwiningMap (X).representation :=
  SmoothRep.hom (F.map (SmoothRep.ofHom (A := SmoothRep.of σ hs) (B := SmoothRep.of σ hs) f))

/-- The square with the transported operator commutes before any sign choice. -/
theorem square (f : σ.IntertwiningMap σ) (x : X) :
    L.comparison (image (F := F) (hs := hs) f x) = SmoothRep.hom (dualMap M.D M.ι M.ι
      (restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem M.temperedSmooth
        M.temperedMem f)).hom (L.comparison x) := by
  let e : (M.D.obj M.tempered).obj.representation.Equiv (ρ.comp M.restrict) :=
    SmoothRep.equivOfIso (M.Q.ι.mapIso M.ι)
  change e (L.ident (image (F := F) (hs := hs) f x)) = e (SmoothRep.hom (M.D.map
    (restrictHom M.Q M.restrict M.temperedSmooth M.temperedMem M.temperedSmooth
      M.temperedMem f)).hom (e.symm (e (L.ident x))))
  rw [Representation.Equiv.symm_apply_apply]
  exact congrArg e (L.natural f x)

variable {K : Subgroup G} (D : IndexTwo K)

/-- It suffices to check the chosen outside involution. The target remembers the
actual character even when it is nontrivial. -/
def signedEquiv (range : K ≤ M.restrict.range) (χ : G →* ℂˣ) (triv : ∀ h : K, χ h = 1)
    (outside : ∀ x : X, L.comparison ((X).representation D.ε x) =
      (χ D.ε : ℂ) • ρ D.ε (L.comparison x)) : (X).representation.Equiv (twist χ ρ) where
  toLinearEquiv := L.comparison.toLinearEquiv
  isIntertwining' g := by
    apply LinearMap.ext
    apply D.intertwines_of_component (ρ := (X).representation) (σ := twist χ ρ)
      L.comparison.toLinearEquiv.toLinearMap _ outside g
    intro h x
    change L.comparison ((X).representation h x) = (χ h : ℂ) • ρ h (L.comparison x)
    rw [triv, Units.val_one, one_smul]
    obtain ⟨a, ha⟩ := range h.property
    rw [← ha]
    exact Representation.IntertwiningMap.isIntertwining _ _ L.comparison.toIntertwiningMap a x

/-- A single character on the whole induction cancels in the conjugation. The map
obtained here restricts to `dualMap` with the same `M.ι` on both sides. -/
theorem fullEndomorphisms (stable : M.Q.IsStableUnderRetracts)
    (χ : G →* ℂˣ) (e : (X).representation.Equiv (twist χ ρ))
    (he : ∀ x : X, e x = L.comparison x) : M.FullEndomorphisms := by
  refine ⟨stable, fun f => ?_⟩
  let t := e.toIntertwiningMap.comp ((image (F := F) (hs := hs) f).comp e.symm.toIntertwiningMap)
  refine ⟨untwistIntertwining χ t, ?_⟩
  apply M.Q.hom_ext
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply DFunLike.ext
  intro y
  change SmoothRep.hom (dualMap M.D M.ι M.ι (restrictHom M.Q M.restrict
    M.temperedSmooth M.temperedMem M.temperedSmooth M.temperedMem f)).hom y =
      e (image (F := F) (hs := hs) f (e.symm y))
  rw [he, L.square, ← he, Representation.Equiv.apply_symm_apply]

/-- The outside equation alone, in addition to the identification on the restriction,
controls all full-group endomorphisms. -/
theorem fullEndomorphisms_of_component (stable : M.Q.IsStableUnderRetracts)
    (range : K ≤ M.restrict.range) (χ : G →* ℂˣ) (triv : ∀ h : K, χ h = 1)
    (outside : ∀ x : X, L.comparison ((X).representation D.ε x) =
      (χ D.ε : ℂ) • ρ D.ε (L.comparison x)) : M.FullEndomorphisms :=
  L.fullEndomorphisms stable χ (L.signedEquiv D range χ triv outside) (fun _ => rfl)

/-- In the two-support case it suffices to compare the outside operators on just
the identity support. Their squares force the same sign on the other support. -/
theorem outside_of_support (P : D.Support (X).representation) (χ : G →* ℂˣ)
    (first : ∀ x : X, L.comparison ((X).representation D.ε (P.p x)) =
      (χ D.ε : ℂ) • ρ D.ε (L.comparison (P.p x))) (x : X) :
    L.comparison ((X).representation D.ε x) = (χ D.ε : ℂ) • ρ D.ε (L.comparison x) := by
  let e := (X).representation D.ε
  let t := (twist χ ρ) D.ε
  have h : ∀ y, L.comparison (e (P.p y)) = t (L.comparison (P.p y)) := first
  have h₁ : ∀ y, e (e y) = y := D.epsilon_epsilon (X).representation
  have h₂ : ∀ y, t (t y) = y := D.epsilon_epsilon (twist χ ρ)
  have hx : P.p x + e (P.p (e x)) = x := P.total x
  change L.comparison (e x) = t (L.comparison x)
  rw [← hx, map_add, h₁, map_add, h, map_add, h, map_add, h₂]

/-- Criterion using the identity support on the terminal side. -/
theorem fullEndomorphisms_of_support (stable : M.Q.IsStableUnderRetracts)
    (range : K ≤ M.restrict.range) (P : D.Support (X).representation)
    (χ : G →* ℂˣ) (triv : ∀ h : K, χ h = 1)
    (first : ∀ x : X, L.comparison ((X).representation D.ε (P.p x)) =
      (χ D.ε : ℂ) • ρ D.ε (L.comparison (P.p x))) : M.FullEndomorphisms :=
  L.fullEndomorphisms_of_component D stable range χ triv (L.outside_of_support D P χ first)

end TerminalComparison
end Langlands.Endoscopy.CoTempered.AubertModel
