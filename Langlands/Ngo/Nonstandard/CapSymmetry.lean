import Langlands.Ngo.Support.CharacterSymmetry

/-! # Equivariant reflection from a geometric degree-two operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

section Reflection
variable [TopologicalSpace.NoetherianSpace X] (h : HasMiddleCut ℓ X 0)
    {A : Db ℓ X} (L : A ⟶ A⟦(2 : ℤ)⟧)

/-- The effect of a degree-two operator on one perverse degree. -/
def lefschetzStep (n : ℤ) : (perverseCohomology ℓ X h n).obj A ⟶
    (perverseCohomology ℓ X h (n + 2)).obj A :=
  ObjectProperty.homMk (((middleTStructure ℓ X h).truncGELE 0 0).map
    (L⟦n⟧' ≫ (shiftFunctorAdd' (Db ℓ X) 2 n (n + 2) (by omega)).inv.app A))

/-- Commutation need only hold after taking perverse cohomology. -/
def PerverseCommutes (f : A ⟶ A) : Prop :=
  ∀ n : ℤ, (perverseCohomology ℓ X h n).map (f ≫ L) =
    (perverseCohomology ℓ X h n).map (L ≫ f⟦(2 : ℤ)⟧')

theorem PerverseCommutes.of_commutes {f : A ⟶ A} (hf : f ≫ L = L ≫ f⟦(2 : ℤ)⟧') :
    PerverseCommutes h L f := fun n => congrArg (perverseCohomology ℓ X h n).map hf

private theorem step_commutes (f : A ⟶ A) (hf : PerverseCommutes h L f) (n : ℤ) :
    (perverseCohomology ℓ X h n).map f ≫ lefschetzStep h L n =
      lefschetzStep h L n ≫ (perverseCohomology ℓ X h (n + 2)).map f := by
  apply (heart ℓ X).ι.map_injective
  let F := (middleTStructure ℓ X h).truncGELE 0 0
  let e := shiftFunctorAdd' (Db ℓ X) 2 n (n + 2) (by omega)
  change F.map (f⟦n⟧') ≫ F.map (L⟦n⟧' ≫ e.inv.app A) =
    F.map (L⟦n⟧' ≫ e.inv.app A) ≫ F.map (f⟦n + 2⟧')
  have shifted := congrArg (heart ℓ X).ι.map (hf n)
  change F.map ((f ≫ L)⟦n⟧') = F.map ((L ≫ f⟦(2 : ℤ)⟧')⟦n⟧') at shifted
  simp only [Functor.map_comp] at shifted
  have natural : f⟦(2 : ℤ)⟧'⟦n⟧' ≫ e.inv.app A = e.inv.app A ≫ f⟦n + 2⟧' :=
    e.inv.naturality f
  rw [F.map_comp, ← Category.assoc, shifted, Category.assoc, ← F.map_comp, natural,
    F.map_comp, Category.assoc]

/-- The `k`-fold composite, with a specified target degree. -/
def lefschetzPower (n : ℤ) (k : ℕ) (m : ℤ) (hm : m = n + 2 * (k : ℤ)) :
    (perverseCohomology ℓ X h n).obj A ⟶ (perverseCohomology ℓ X h m).obj A :=
  match k with
  | 0 => eqToHom (congrArg (fun i => (perverseCohomology ℓ X h i).obj A) (show n = m by omega))
  | k + 1 => lefschetzStep h L n ≫ lefschetzPower (n + 2) k m (by omega)

private theorem power_commutes (f : A ⟶ A) (hf : PerverseCommutes h L f)
    (n : ℤ) (k : ℕ) (m : ℤ) (hm : m = n + 2 * (k : ℤ)) :
    (perverseCohomology ℓ X h n).map f ≫ lefschetzPower h L n k m hm =
      lefschetzPower h L n k m hm ≫ (perverseCohomology ℓ X h m).map f := by
  induction k generalizing n with
  | zero =>
    have he : n = m := by omega
    subst n
    simp [lefschetzPower]
  | succ k ih =>
    rw [lefschetzPower, ← Category.assoc, step_commutes h L f hf, Category.assoc, ih,
      Category.assoc]

/-- Untwisted relative Lefschetz condition after choosing geometric Tate coordinates. -/
def HasLefschetzPowers (s d : ℕ) : Prop :=
  ∀ n : ℤ, ∀ _hn : n < (s : ℤ) + d,
    IsIso (lefschetzPower h L n ((s : ℤ) + d - n).toNat (2 * ((s : ℤ) + d) - n) (by omega))

theorem HasLefschetzPowers.reflection {Γ : Type v} [CommGroup Γ] {s d : ℕ}
    (hl : HasLefschetzPowers h L s d) (φ : Γ → End A)
    (ρ : ∀ n, Γ →* End ((perverseCohomology ℓ X h n).obj A))
    (lifts : ∀ n g, (perverseCohomology ℓ X h n).mapEnd A (φ g) = ρ n g)
    (comm : ∀ g, PerverseCommutes h L (φ g).asHom) :
    EquivariantReflection ℓ h A s d ρ := by
  intro n hn m
  have hi := hl n hn
  have hm : m = n + 2 * (((s : ℤ) + d - n).toNat : ℤ) := by omega
  refine ⟨asIso (lefschetzPower h L n ((s : ℤ) + d - n).toNat m hm), ?_⟩
  intro g
  rw [← lifts, ← lifts]
  exact power_commutes h L (φ g).asHom (comm g) n _ m _

end Reflection

end Langlands.Ngo.Nonstandard
