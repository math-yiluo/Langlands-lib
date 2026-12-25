import Langlands.Endoscopy.CoTempered.FieldExchange
import Langlands.Endoscopy.CoTempered.StarCatalogProof
import Langlands.Endoscopy.Parameter.ParityChangeBasisProof

/-! # The permutation induced by exchange of factors on field representations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure
universe u t v k i g r o

namespace FieldExchange

/-- Two field representations whose dimension–class pairs agree after the
exchange of the special linear factors have exchanged characters, and parity
of the second transfers to the first. -/
private theorem compare {W : Type u} [Group W] [TopologicalSpace W] {m n : ℕ}
    (σ : ARep nonarchimedean W m) (ρ : ARep nonarchimedean W n)
    (h : (⟨m, aClassOf σ⟩ : Σ j, AClass nonarchimedean W j) =
      ⟨n, aClassOf (swapRep ρ)⟩) :
    (∀ w d a, Matrix.trace (σ.val ((w,d),a)).val = Matrix.trace (ρ.val ((w,a),d)).val) ∧
    ∀ (D : ConjugationData W) (ε : ℂ),
      HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) ρ.val ε →
      HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) σ.val ε := by
  have e : m = n := congrArg Sigma.fst h
  subst n
  have hc : aClassOf σ = aClassOf (swapRep ρ) := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨g,hg⟩ := Quotient.exact hc
  constructor
  · intro w d a
    have he : g * σ.val ((w,d),a) = ρ.val ((w,a),d) * g := hg ((w,d),a)
    rw [← Matrix.trace_units_conj g, ← Units.val_mul, he, ← Units.val_mul, mul_inv_cancel_right]
  · intro D ε hp
    have he : changeBasis σ.val g = (swapRep ρ).val := by
      ext1 z
      change g * σ.val z * g⁻¹ = _
      rw [hg z, mul_inv_cancel_right]
    apply ((parityChangeBasis _ ((D.prodTrivial SL₂).prodTrivial SL₂) _ σ.val g).2.1 ε).mp
    rw [he]
    obtain ⟨hε, B, ⟨hB, hi⟩, ht⟩ := hp
    refine ⟨hε, B, ⟨hB, ?_⟩, ht⟩
    rintro ⟨⟨w,d⟩,a⟩ x y
    exact hi ((w,a),d) x y

end FieldExchange

/-- Trace recognition and linear independence of the block characters give
the unique exchanging permutation. -/
theorem fieldExchangeOf (catalog : StarCatalogStatement.{t,v,k,i,g,r,o,u}) :
    FieldExchangeStatement.{u,t,v,k,i,g,r,o} := by
  intro V _ _ K B P M A h
  have compatible : GroundCompatible M.models := by
    intro x y w w'
    rw [← Subtype.val_inj, M.agrees, M.agrees, P.base.injective.eq_iff]
  have ind := (catalog A M.models compatible).2 A.base
  choose s hs using h
  have cmp := fun b => FieldExchange.compare (M.rep (s b)) (M.rep b) (hs b)
  have tr (x : Key K) b w d a :
      Matrix.trace ((B.block x.G x.field_eq (s b)).val ((w,d),a)).val =
        Matrix.trace ((B.block x.G x.field_eq b).val ((w,a),d)).val := by
    obtain ⟨w,rfl⟩ := (M.models.weil x.G x.field_eq).symm.surjective w
    rw [M.models.trace, M.models.trace]
    exact (cmp b).1 w d a
  have inv : Function.Involutive s := by
    intro b
    apply ind.injective
    funext ⟨⟨w,d⟩,a⟩
    exact (tr A.base (s b) w d a).trans (tr A.base b w a d)
  refine ⟨⟨s,s,inv,inv⟩, hs, inv, fun x => ⟨tr x, ?_⟩, ?_⟩
  · intro b hb
    exact (M.good _ _).mpr ((cmp b).2 _ _ ((M.good _ _).mp hb))
  · intro r hr
    ext b
    apply ind.injective
    funext ⟨⟨w,d⟩,a⟩
    exact ((hr A.base).trace b w d a).trans (tr A.base b w d a).symm

/-- The closure condition on the field representations induces a unique
involutive permutation of the block labels that exchanges the special linear
arguments at every key. -/
theorem fieldExchange : FieldExchangeStatement.{u,t,v,k,i,g,r,o} :=
  fieldExchangeOf starCatalog

end Langlands.Endoscopy.CoTempered
