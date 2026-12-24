import Langlands.Stabilization.Local.CentralImage
import Langlands.Stabilization.Local.FixedNorm
import Langlands.Stabilization.Local.WeightedCharacters.LeviCentre

/-! # Change of adjoint quotient in twisted Weil cohomology -/

noncomputable section

namespace Langlands.Stabilization.Local.LeviComparison

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW Multiplicative
open DualTwist TwistedTerms WeilLocalization WeightedCharacters

universe u

variable {Γ : Type u} [Group Γ] {W : Type} [Group W] [TopologicalSpace W]

section Classes

variable {A B : Type} [CommGroup A] [TopologicalSpace A] [CommGroup B]
  [TopologicalSpace B] [IsTopologicalGroup B] (T : Terms Γ A B) (q : W →* Γ)

/-- Fixed points of the second torus. -/
def invariants : Subgroup B where
  carrier := {b | ∀ g, T.second g b = b}
  one_mem' g := map_one _
  mul_mem' hx hy g := by rw [map_mul, hx g, hy g]
  inv_mem' hx g := by rw [map_inv, hx g]

/-- The identity component of the fixed points, viewed inside the second torus. -/
def component : Subgroup B :=
  (Subgroup.connectedComponentOfOne (invariants T)).map (invariants T).subtype

/-- Divide by cochains and by the image of the connected fixed torus. -/
def coarse : Setoid (Cocycle T q) where
  r x y := ∃ (a : A) (c : B), c ∈ component T ∧ y.b = x.b * T.d a * c ∧
    ∀ g, y.f g = a⁻¹ * x.f g * T.first (q g) a
  iseqv := by
    constructor
    · exact fun x => ⟨1, 1, (component T).one_mem, by simp, fun g => by simp⟩
    · rintro x y ⟨a, c, hc, ha, h⟩
      refine ⟨a⁻¹, c⁻¹, (component T).inv_mem hc, ?_, fun g => ?_⟩
      · rw [ha, map_inv, mul_right_comm _ c, mul_inv_cancel_right, mul_inv_cancel_right]
      · rw [h, inv_inv, map_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
          mul_inv_cancel_right]
    · rintro x y z ⟨a, c, hc, ha, h⟩ ⟨b, d, hd, hb, k⟩
      refine ⟨a * b, c * d, (component T).mul_mem hc hd, ?_, fun g => ?_⟩
      · rw [hb, ha, map_mul]
        ac_rfl
      · rw [k, h, mul_inv_rev, map_mul]
        ac_rfl

abbrev Classes := Quotient (coarse T q)

end Classes

variable {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {q : W →* Γ} {S : Set D.I}

scoped instance leviNormal (D : BasedDatum.{0,0,0}) (S : Set D.I) :
    (leviCentre D S).Normal :=
  ⟨fun n hn g => by rwa [mul_comm g, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- On the Levi centre a torus action twisted by the Levi Weyl group
still acts by permutations of the simple coroot coordinates. -/
structure LeviAction (σ : Γ →* D.datum.Aut) (S : Set D.I) : Prop where
  simple : S ⊆ D.simple
  stable : ∀ g, leviCentre D S ≤ (leviCentre D S).comap (dualAction D (σ g)).toMonoidHom
  coordinates : ∀ (g : Γ) (i : D.simple), ∃ j : D.simple, ∀ t ∈ leviCentre D S,
    dualAction D (σ g) t (ofAdd (D.datum.coroot i)) = t (ofAdd (D.datum.coroot j))

/-- Change from the full adjoint torus to the Levi adjoint torus. -/
def down (D : BasedDatum.{0,0,0}) (S : Set D.I) :
    Second D →* (DualTorus D ⧸ leviCentre D S) :=
  QuotientGroup.map _ _ (MonoidHom.id _) fun t ht i _ => (mem_dualCentre D t).mp ht i

variable (hσ : ∀ g, Commute (σ g) θ.val) (hM : LeviAction σ S)

/-- Twisted complex with the Levi adjoint torus as second term. -/
def leviTerms : Terms Γ (First D θ) (DualTorus D ⧸ leviCentre D S) where
  first := (terms D θ σ hσ).first
  second := quotientAction D σ (leviCentre D S) hM.stable
  d := (QuotientGroup.mk' (leviCentre D S)).comp (reduced D θ)
  equivariant := by
    intro g x
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (neutral D θ) x
    exact congrArg (QuotientGroup.mk' (leviCentre D S)) (difference_action D θ σ hσ g t)

/-- Projection of continuous cocycle pairs, keeping the first coordinate. -/
def project (x : Cocycle (terms D θ σ hσ) q) : Cocycle (leviTerms hσ hM) q where
  f := x.f
  continuous := x.continuous
  law := x.law
  b := down D S x.b
  compat := by
    intro g
    have e (b : Second D) : (leviTerms hσ hM).second (q g) (down D S b) =
        down D S ((terms D θ σ hσ).second (q g) b) := by
      obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective (dualCentre D) b
      rfl
    rw [e, x.compat, map_mul]
    rfl

/-- The image in the complex of the torus and its Levi adjoint quotient
is cohomologous to the prescribed central cocycle paired with one. -/
def Over (y : Cocycle (leviTerms hσ hM) q) (a : centralCocycles D (CentralImage.action D σ q)) :
    Prop :=
  ∃ t : DualTorus D, QuotientGroup.mk' (leviCentre D S) t = y.b ∧
    ∀ g, (a.val g).val = reduced D θ (y.f g) * t / dualAction D (σ (q g)) t

/-- Mœglin–Waldspurger X.9, lemma on pp. 1251–1252. Projection is
injective after dividing out the connected fixed components and admits
a lift over a given central cocycle, already at the level of pairs. -/
def Statement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [Fintype Γ] {W : Type} [Group W] [TopologicalSpace W]
    {D : BasedDatum.{0,0,0}} {θ : basedAutomorphisms D.datum D.base}
    {σ : Γ →* D.datum.Aut} {S : Set D.I} (hσ : ∀ g, Commute (σ g) θ.val)
    (hM : LeviAction σ S) (q : W →* Γ), Function.Surjective q →
    ∃ j : Classes (terms D θ σ hσ) q → Classes (leviTerms hσ hM) q,
      Function.Injective j ∧
      (∀ x, j (Quotient.mk _ x) = Quotient.mk _ (project hσ hM x)) ∧
      ∀ y (a : centralCocycles D (CentralImage.action D σ q)), Over hσ hM y a →
        ∃ x, project hσ hM x = y ∧
          CentralImage.Image hσ (Quotient.mk _ x) (centralClass D _ a)

end Langlands.Stabilization.Local.LeviComparison
