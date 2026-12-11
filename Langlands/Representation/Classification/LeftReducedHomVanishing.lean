import Langlands.Representation.Classification.InverseTransposeHelpers
import Langlands.Representation.Classification.LeftCuspidalDerivativeStatement
import Langlands.Representation.Classification.MoeglinWaldspurgerCastCalculus
import Langlands.Representation.Classification.CuspidalProductContragredient
import Langlands.Representation.Classification.SegmentHeadSupportStep
import Langlands.Representation.Classification.SupercuspidalSupport
import Langlands.Representation.Exponents.ExactFunctorJordanHolderTransport
import Langlands.Representation.Exponents.MaximalLeviBlockTwists

/-!
# Vanishing of intertwining maps into products with a cuspidal left factor

If a finite-length representation `X` of `GL_m(F)` is left `A`-reduced for an actual
supercuspidal `A`, and `Y` embeds into a normalized product `A × σ`, then every
intertwining map `X → Y` vanishes: a nonzero map has a nonzero finite-length image, an
irreducible subrepresentation `Z` of the image is a subquotient of `X` and embeds into
`A × σ`. The module also records the behaviour of the inverse-transpose pullback
`θ` (`hermitianItPullback`) used to apply this to right ends: `θ` keeps the linear maps,
reverses binary products, and sends a supercuspidal representation to its smooth dual
(Gelfand–Kazhdan).
-/

noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory

namespace Langlands.Classification.LeftReducedHomVanishing

open GeneralLinear PadicField.TopologicalData MoeglinWaldspurger.Derivation

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

section Criterion

/-- **Hom vanishing.** A map from a finite-length left `A`-reduced representation to a
subrepresentation of `A × σ` (after rank transport) is zero. -/
theorem eq_zero_of_leftReduced {d m k : ℕ}
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d))
    {X Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    (hX : letI := T.topology; X.HasFiniteLength)
    (hred : LeftCuspidalDerivative.LeftReduced F T A X)
    (h : d + k = m)
    (σ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear k F.Carrier))
    (hY : letI := T.topology; SmoothRep.IsSubrepresentation Y
      (T.castRank h ((T.binaryNormalizedProductFunctor d k).obj (A.obj, σ))))
    (g : letI := T.topology; X.representation.IntertwiningMap Y.representation) :
    g = 0 := by
  let := T.topology
  by_contra hg
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg (Representation.IntertwiningMap.ext (LinearMap.ext hall))
  let f : X ⟶ Y := SmoothRep.ofHom g
  let I := SmoothRep.image f
  have : Nontrivial I :=
    ⟨⟨⟨g x, ⟨x, rfl⟩⟩, 0, fun h => hx (congrArg Subtype.val h)⟩⟩
  let q : X ⟶ I := SmoothRep.ofHom {
    toLinearMap := (SmoothRep.hom f).toLinearMap.rangeRestrict
    isIntertwining' g' := by
      ext v
      exact Subtype.ext
        (Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f) g' v) }
  have hIX : SmoothRep.IsSubquotient I X :=
    SmoothRep.isSubquotient_iff_exists.mpr
      ⟨X, 𝟙 X, q, Function.injective_id, LinearMap.surjective_rangeRestrict _⟩
  have hI : I.HasFiniteLength :=
    Aubert.General.RepresentedParabolic.hasFiniteLength_of_isSubquotient hX hIX
  obtain ⟨Z, hZ, j, hj⟩ := SegmentHeadSupport.exists_irreducible_subrepresentation hI
  have hZX : SmoothRep.IsSubquotient Z X :=
    Aubert.General.RepresentedParabolic.isSubquotient_trans'
      (SmoothRep.IsSubrepresentation.isSubquotient ⟨j, hj⟩) hIX
  obtain ⟨e, he⟩ := hY
  refine hred Z hZ hZX k h σ ⟨j ≫ SmoothRep.imageι f ≫ e, ?_⟩
  exact he.comp ((SmoothRep.subtype_injective Y (SmoothRep.hom f).range).comp hj)

end Criterion

section InverseTranspose

variable {N : ℕ}

/-- Inverse-transpose pullback of an intertwining map, with the same linear map. -/
def itPullbackHom
    {X Y : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear N F.Carrier)}
    (g : letI := T.topology; X.representation.IntertwiningMap Y.representation) :
    letI := T.topology
    (hermitianItPullback F T X).representation.IntertwiningMap
      (hermitianItPullback F T Y).representation :=
  letI := T.topology
  { toLinearMap := g.toLinearMap
    isIntertwining' := fun h => g.isIntertwining' (GeneralLinear.inverseTranspose N F.Carrier h) }

theorem itPullbackHom_apply
    {X Y : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear N F.Carrier)}
    (g : letI := T.topology; X.representation.IntertwiningMap Y.representation) (v : X) :
    itPullbackHom T g v = g v := rfl

/-- Inverse-transpose pullback of a morphism of smooth representations. -/
def itPullbackMap
    {X Y : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear N F.Carrier)}
    (f : letI := T.topology; X ⟶ Y) :
    letI := T.topology
    hermitianItPullback F T X ⟶ hermitianItPullback F T Y :=
  letI := T.topology
  SmoothRep.ofHom (itPullbackHom T (SmoothRep.hom f))

/-- Inverse-transpose pullback of an isomorphism, with the same linear maps. -/
def itPullbackIso
    {X Y : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear N F.Carrier)}
    (e : letI := T.topology; X ≅ Y) :
    letI := T.topology
    hermitianItPullback F T X ≅ hermitianItPullback F T Y := by
  letI := T.topology
  let E := SmoothRep.equivOfIso e
  refine SmoothRep.mkIso (Representation.Equiv.mk E.toLinearEquiv fun g => ?_)
  ext v
  exact Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap
    (GeneralLinear.inverseTranspose N F.Carrier g) v

/-- Inverse transpose commutes with the literal rank transport. -/
theorem itPullback_castRank {r s : ℕ} (h : r = s)
    (X : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier)) :
    hermitianItPullback F T (T.castRank h X) = T.castRank h (hermitianItPullback F T X) := by
  subst h
  rfl

variable {T}

theorem CastIso.itPullback {r s : ℕ}
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)}
    {Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear s F.Carrier)}
    (h : CastIso T X Y) :
    CastIso T (hermitianItPullback F T X) (hermitianItPullback F T Y) := by
  obtain ⟨rfl, ⟨e⟩⟩ := h
  exact ⟨rfl, ⟨itPullbackIso T e⟩⟩

theorem Embeds.itPullback {r s : ℕ}
    {X : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear r F.Carrier)}
    {Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear s F.Carrier)}
    (h : Embeds T X Y) :
    Embeds T (hermitianItPullback F T X) (hermitianItPullback F T Y) := by
  obtain ⟨rfl, ⟨f, hf⟩⟩ := h
  exact ⟨rfl, ⟨itPullbackMap T f, hf⟩⟩

variable (T)

/-- Inverse transpose reverses the binary shape. -/
theorem binary_reverse_rankCast {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (BlockShape.binary a b ha hb).reverse.rankCast (Nat.add_comm a b) =
      BlockShape.binary b a hb ha := by
  unfold BlockShape.rankCast BlockShape.reverse BlockShape.binary
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A normalized product over a transported shape is the transported product. -/
theorem normalizedProduct_rankCast_obj {m n : ℕ} (C : BlockShape m) (h : m = n)
    (X : letI := T.topology
      ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (C.size i) F.Carrier)) :
    letI := T.topology
    (T.normalizedProductInductionFunctor (C.rankCast h)).obj X =
      T.castRank h ((T.normalizedProductInductionFunctor C).obj X) := by
  subst h
  rfl

/-- **Inverse transpose reverses binary products** of positive ranks:
`θ(P × Q) ≅ θQ × θP` up to rank transport. -/
theorem castIso_itPullback_binary {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (P : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a F.Carrier))
    (Q : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b F.Carrier)) :
    letI := T.topology
    CastIso T (hermitianItPullback F T ((T.binaryNormalizedProductFunctor a b).obj (P, Q)))
      ((T.binaryNormalizedProductFunctor b a).obj
        (hermitianItPullback F T Q, hermitianItPullback F T P)) := by
  let := T.topology
  have hab : (T.binaryNormalizedProductFunctor a b).obj (P, Q) =
      (T.normalizedProductInductionFunctor (BlockShape.binary a b ha hb)).obj
        ((T.binaryPairFamilyFunctor ha hb).obj (P, Q)) := by
    rw [T.binaryNormalizedProductFunctor_of_pos ha hb]
    rfl
  have hba : (T.binaryNormalizedProductFunctor b a).obj
        (hermitianItPullback F T Q, hermitianItPullback F T P) =
      (T.normalizedProductInductionFunctor (BlockShape.binary b a hb ha)).obj
        ((T.binaryPairFamilyFunctor hb ha).obj
          (hermitianItPullback F T Q, hermitianItPullback F T P)) := by
    rw [T.binaryNormalizedProductFunctor_of_pos hb ha]
    rfl
  obtain ⟨e⟩ := hermitianItPullbackProductIso F T (Nat.add_pos_left ha b)
    (BlockShape.binary a b ha hb) ((T.binaryPairFamilyFunctor ha hb).obj (P, Q))
  rw [hab]
  refine (castIso_of_iso e).trans ⟨Nat.add_comm a b, ?_⟩
  rw [← normalizedProduct_rankCast_obj, hba]
  exact hermitianProductFunctor_obj_congr F T (binary_reverse_rankCast ha hb) _ _
    (Function.hfunext rfl fun i i' hi => by
      cases hi
      fin_cases i <;> rfl)

/-- **Gelfand–Kazhdan**: the inverse-transpose pullback of an irreducible admissible
representation of `GL_N(F)`, `N > 0`, is isomorphic to its smooth dual. -/
theorem nonempty_itPullback_iso_contragredient (hN : 0 < N)
    (A : letI := T.topology; SmoothRep.{0, uF, uV} ℂ (GeneralLinear N F.Carrier))
    (hadm : letI := T.topology; A.IsAdmissible) (hirr : letI := T.topology; A.IsIrreducible) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup N
    Nonempty (hermitianItPullback F T A ≅ A.contragredient) := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup N
  obtain ⟨E⟩ := hermitianGelfandKazhdanEquiv F T hN A.representation hadm hirr
  exact ⟨SmoothRep.mkIso E⟩

/-- **Gelfand–Kazhdan for a supercuspidal representation**: its inverse-transpose
pullback is its smooth dual `dualRep`. -/
theorem nonempty_itPullback_iso_dualRep {d : ℕ} (hd : 0 < d)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := d)) :
    letI := T.topology
    Nonempty (hermitianItPullback F T A.obj ≅
      (CuspidalProductContragredient.dualRep T A).obj) := by
  letI := T.topology
  letI := T.generalLinearTopologicalGroup d
  obtain ⟨E⟩ := hermitianGelfandKazhdanEquiv F T hd A.obj.representation A.property.2.1
    A.property.1
  exact ⟨SmoothRep.mkIso E⟩

/-- **Hom vanishing through inverse transpose.** If `θX` has finite length and is left
`A`-reduced, and `θY` embeds into `A × σ` up to rank transport, then every intertwining map
`X → Y` vanishes. -/
theorem eq_zero_of_leftReduced_itPullback {d m k : ℕ}
    (A : letI := T.topology; SupercuspidalRep.{uF, max uF uV} (F := F.Carrier) (n := d))
    {X Y : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear m F.Carrier)}
    (hX : letI := T.topology; (hermitianItPullback F T X).HasFiniteLength)
    (hred : LeftCuspidalDerivative.LeftReduced F T A (hermitianItPullback F T X))
    (σ : letI := T.topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear k F.Carrier))
    (hY : Embeds T (hermitianItPullback F T Y)
      (letI := T.topology; (T.binaryNormalizedProductFunctor d k).obj (A.obj, σ)))
    (g : letI := T.topology; X.representation.IntertwiningMap Y.representation) :
    g = 0 := by
  let := T.topology
  have h : d + k = m := hY.1.symm
  have h0 := eq_zero_of_leftReduced T A hX hred h σ (hY.isSubrepresentation_castRank h)
    (itPullbackHom T g)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have := congrArg (fun φ : (hermitianItPullback F T X).representation.IntertwiningMap
    (hermitianItPullback F T Y).representation => φ v) h0
  exact this

end InverseTranspose

end Langlands.Classification.LeftReducedHomVanishing
