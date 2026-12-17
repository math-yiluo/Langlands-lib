import Langlands.Ngo.Support.GeometricTatePolarization
import Langlands.AbelianScheme.GeometricChevalleyTateProof
import Langlands.AbelianScheme.GeometricChevalleyInvarianceProof
import Langlands.AbelianScheme.StructureCohomologyVanishing

/-! # Descent of the polarization to a Chevalley quotient -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.CommGroupScheme

/-- Functoriality on geometric Tate spaces with algebraic closure coefficients. -/
theorem tateSpaceMap_comp {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    {G H K : CommGroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H) (g : H ⟶ K) :
    tateSpaceMap ℓ (f ≫ g) = (tateSpaceMap ℓ g).comp (tateSpaceMap ℓ f) := by
  unfold tateSpaceMap
  change (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
    (groupHom f ≫ groupHom g)).baseChange (PadicAlgCl ℓ) = _
  rw [GroupScheme.Tate.PrimeAdic.rationalMap_comp, LinearMap.baseChange_comp]

end Langlands.CommGroupScheme

namespace Langlands.Ngo.Support

open CommGroupScheme AbelianScheme

/-- Descent along a split surjection identifies alternating forms with radical `ker p`
with pullbacks of nondegenerate alternating forms on the target. -/
private theorem alt_descends_iff {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (p : V →ₗ[F] W) (β : W →ₗ[F] V)
    (hβ : p.comp β = LinearMap.id) (ω : LinearMap.BilinForm F V) :
    (ω.IsAlt ∧ LinearMap.ker ω = LinearMap.ker p) ↔
      ∃! b : LinearMap.BilinForm F W,
        b.IsAlt ∧ b.Nondegenerate ∧ ∀ x y, b (p x) (p y) = ω x y := by
  have hsec (x : W) : p (β x) = x := LinearMap.congr_fun hβ x
  constructor
  · rintro ⟨halt, hker⟩
    have hleft (x : V) : ω (β (p x)) = ω x := by
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hker, LinearMap.mem_ker,
        map_sub, hsec, sub_self]
    let b : LinearMap.BilinForm F W := ω.compl₁₂ β β
    have hb (x y : V) : b (p x) (p y) = ω x y := by
      change ω (β (p x)) (β (p y)) = ω x y
      rw [hleft, ← halt.neg_eq, hleft, halt.neg_eq]
    have hbalt : b.IsAlt := fun x => halt.self_eq_zero (β x)
    have hsep (x : W) (hx : ∀ y, b x y = 0) : x = 0 := by
      have hz : β x ∈ LinearMap.ker ω := by
        apply LinearMap.mem_ker.mpr
        ext y
        change ω (β x) y = 0
        rw [← hb, hsec, hx]
      rw [hker, LinearMap.mem_ker, hsec] at hz
      exact hz
    refine ⟨b, ⟨hbalt, ⟨hsep, fun y hy => hsep y (fun x => hbalt.eq_iff.mpr (hy x))⟩,
      hb⟩, ?_⟩
    rintro c ⟨-, -, hc⟩
    ext x y
    have e := hc (β x) (β y)
    rw [hsec, hsec] at e
    exact e
  · rintro ⟨b, ⟨hbalt, hnd, hb⟩, -⟩
    refine ⟨fun x => (hb x x).symm.trans (hbalt.self_eq_zero _), ?_⟩
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hx
      apply hnd.1
      intro y
      have e := hb x (β y)
      rw [hsec, hx] at e
      exact e
    · intro hx
      ext y
      change ω x y = 0
      rw [← hb, hx, map_zero, LinearMap.zero_apply]

/-- Factoring the second quotient through the first gives one inclusion of Tate kernels. -/
private theorem ker_tateSpaceMap_le {k : Type u} [Field k] [IsAlgClosed k]
    (ℓ : ℕ) [Fact ℓ.Prime] {G : CommGroupScheme (Spec (CommRingCat.of k))}
    {A B : AbelianScheme (Spec (CommRingCat.of k))}
    {q : G ⟶ A.toCommGroupScheme} {r : G ⟶ B.toCommGroupScheme}
    (hq : IsGeometricChevalleyQuotient G A q) (hr : IsGeometricChevalleyQuotient G B r) :
    LinearMap.ker (tateSpaceMap ℓ q) ≤ LinearMap.ker (tateSpaceMap ℓ r) := by
  obtain ⟨e, he, -⟩ := (chevalleyQuotientUniqueness k G).1 A B q r hq hr
  intro x hx
  rw [LinearMap.mem_ker, ← he, tateSpaceMap_comp, LinearMap.comp_apply,
    LinearMap.mem_ker.mp hx, map_zero]

/-- Descent and independence of the radical test in §7.1.4. -/
theorem geometricTatePolarization : GeometricTatePolarizationStatement.{u} := by
  intro k _ _ ℓ _ hℓ G d hd hconn A a ha q hq ω
  obtain ⟨-, he, -, ⟨β, hβ⟩, -⟩ := geometricChevalleyTate k ℓ hℓ G d hd hconn A a ha q hq
  constructor
  · unfold IsTatePolarizationAt
    rw [← LinearMap.exact_iff.mp he]
    exact alt_descends_iff _ β hβ ω
  · intro B r hr
    obtain ⟨b, hb⟩ := exists_hasRelativeDimension_of_field B
    obtain ⟨-, he', -⟩ := geometricChevalleyTate k ℓ hℓ G d hd hconn B b hb r hr
    have hker := le_antisymm (ker_tateSpaceMap_le ℓ hq hr) (ker_tateSpaceMap_le ℓ hr hq)
    unfold IsTatePolarizationAt
    rw [← LinearMap.exact_iff.mp he, ← LinearMap.exact_iff.mp he', hker]

end Langlands.Ngo.Support
