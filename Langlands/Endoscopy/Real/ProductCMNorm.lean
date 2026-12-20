import Langlands.Endoscopy.Real.ProductCMCompatibility
import Langlands.Endoscopy.Real.ProductCMRamification

/-! # The local norm at the selected place of the CM extension -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.CompletionPadic Global.AdelicFunctoriality Global.CMHalfWeight
  Global.Harris.CMFiniteRealCharacterExtension ClassFieldTheory.Global IsDedekindDomain
open NumberField (IsCMField IsTotallyReal)
open Algebra (IsQuadraticExtension)
open scoped NumberField Global.AdelicFunctoriality.FiniteExtension

universe u v w
variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Field E] [NumberField E]
  [IsCMField E]

namespace Axis

open private exists_action from Langlands.Endoscopy.Real.ProductCMCompatibility

variable (B : Axis E)

theorem project_conj (x : Ideles E) :
    B.plane.conj (finiteIdeleProjection E B.w x) = finiteIdeleProjection E B.w (ideleConj x) :=
  Units.ext ((exists_action B).choose_spec.1 x)

theorem insert_conj (y : (FiniteCompletion E B.w)ˣ) :
    ideleConj (finiteIdeleInclusion E B.w y) = finiteIdeleInclusion E B.w (B.plane.conj y) :=
  (exists_action B).choose_spec.2 y

theorem order_conj (y : (FiniteCompletion E B.w)ˣ) :
    (topologicalData B.w).ord (B.plane.conj y) = (topologicalData B.w).ord y := by
  let x := finiteIdeleInclusion E B.w y
  let v := finitePlaceEquiv (IsCMField.complexConj E).toRingEquiv B.w
  have h : Valued.v (finiteIdeleProjection E B.w (ideleConj x) : FiniteCompletion E B.w) =
      Valued.v (finiteIdeleProjection E v x : FiniteCompletion E v) :=
    finiteCompletionEquiv_valuation (IsCMField.complexConj E).toRingEquiv B.w _
  rw [show v = B.w from B.fixed, ← B.project_conj, show finiteIdeleProjection E B.w x = y from
    finiteIdeleProjection_inclusion _ _ _] at h
  unfold PadicField.TopologicalData.ord
  rw [FiniteExtension.topologicalData_discreteValuation, h]

end Axis

variable [Algebra K E] [IsTotallyReal K] [IsQuadraticExtension K E] {p : FinitePlace K}

variable (K E) in
/-- The equivalence at infinity is restriction to the base. -/
def places : InfinitePlace E ≃ InfinitePlace K :=
  (IsCMField.equivInfinitePlace E).trans
    (infinitePlaceEquiv (NumberField.CMExtension.equivMaximalRealSubfield K E))

omit [NumberField K] in
theorem places_apply (v : InfinitePlace E) (x : K) :
    places K E v x = v (algebraMap K E x) := rfl

variable (K) in
theorem norm_product (x : Ideles E) :
    ideleInclusion (ideleNorm (K := K) x) = x * ideleConj x := by
  let : Fintype (E ≃ₐ[K] E) := Fintype.ofFinite _
  have hne : (1 : E ≃ₐ[K] E) ≠ conjugation K E := by
    intro h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext (fun a => DFunLike.congr_fun h.symm a))
  rw [ideleInclusion_ideleNorm_eq_prod, aut_pair, Finset.prod_pair hne]
  change ideleEquiv (RingEquiv.refl E) x * ideleConj x = _
  rw [ideleEquiv_refl]; rfl

namespace Radical

variable (R : Radical E p)

local notation "Q" => Subtype.val (placeAbove E p)

theorem fixed_local (y : (FiniteCompletion E R.axis.w)ˣ) :
    R.axis.plane.conj y = y ↔ ∃ a, completionUnitInclusion p Q a = y := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (fixed_iff K (finiteIdeleInclusion E R.axis.w y)).mp (by
      rw [R.axis.insert_conj, h])
    refine ⟨finiteIdeleProjection K p z, ?_⟩
    have hi : finiteIdeleProjection E R.axis.w (ideleInclusion z) =
        completionUnitInclusion p Q (finiteIdeleProjection K p z) :=
      ideleCoordinate_ideleInclusion p Q z
    rw [← hi, hz, finiteIdeleProjection_inclusion]
  · rintro ⟨a, rfl⟩
    let z := finiteIdeleInclusion K p a
    have hi : finiteIdeleProjection E R.axis.w (ideleInclusion z) = completionUnitInclusion p Q a := by
      have h : finiteIdeleProjection E R.axis.w (ideleInclusion z) =
          completionUnitInclusion p Q (finiteIdeleProjection K p z) := ideleCoordinate_ideleInclusion p Q z
      rw [h, show finiteIdeleProjection K p z = a from finiteIdeleProjection_inclusion _ _ _]
    rw [← hi, R.axis.project_conj, (fixed_iff K _).mpr ⟨z, rfl⟩]

/-- The determinant norm of the completed extension on nonzero elements. -/
def normMap (E : Type v) [Field E] [NumberField E] [Algebra K E] (p : FinitePlace K) :
    (FiniteCompletion E (placeAbove E p).1)ˣ →ₜ* (FiniteCompletion K p)ˣ where
  toMonoidHom := Units.map (FiniteExtension.localNorm p (placeAbove E p).1)
  continuous_toFun := (FiniteExtension.continuous_localNorm p (placeAbove E p).1).units_map _

omit [IsCMField E] [IsTotallyReal K] in
include R in
theorem norm_project (x : Ideles E) :
    normMap E p (finiteIdeleProjection E Q x) = finiteIdeleProjection K p (ideleNorm x) := by
  let : Subsingleton (FinitePlacesAbove E p) := ⟨fun a b => R.unique b a⟩
  apply Units.ext
  change FiniteExtension.localNorm p Q (x.val.2 Q) = finiteAdeleNorm (K := K) x.val.2 p
  rw [finiteAdeleNorm_apply, Fintype.prod_subsingleton _ (placeAbove E p)]

theorem norm_mul (y : (FiniteCompletion E R.axis.w)ˣ) :
    completionUnitInclusion p Q (normMap E p y) = y * R.axis.plane.conj y := by
  let x := finiteIdeleInclusion E R.axis.w y
  have h : finiteIdeleProjection E R.axis.w x = y := finiteIdeleProjection_inclusion _ _ _
  have hi : finiteIdeleProjection E R.axis.w (ideleInclusion (ideleNorm (K := K) x)) =
      completionUnitInclusion p Q (finiteIdeleProjection K p (ideleNorm x)) :=
    ideleCoordinate_ideleInclusion p Q _
  rw [norm_product, map_mul, ← R.axis.project_conj, ← R.norm_project] at hi
  change finiteIdeleProjection E R.axis.w x * R.axis.plane.conj (finiteIdeleProjection E R.axis.w x) =
    completionUnitInclusion p Q (normMap E p (finiteIdeleProjection E R.axis.w x)) at hi
  rw [h] at hi
  exact hi.symm

/-- The completed base inclusion and the local determinant norm. -/
def norm : R.axis.plane.Norm (FiniteCompletion K p) where
  incl := (completionUnitInclusion p Q).toMonoidHom
  injective := (isEmbedding_completionUnitInclusion p Q).injective
  fixed := R.fixed_local
  map := normMap E p
  product := R.norm_mul

theorem order_norm (y : (FiniteCompletion E R.axis.w)ˣ) :
    (topologicalData p).ord (R.norm.map y) = (topologicalData R.axis.w).ord y := by
  have h := order_inclusion p Q (normMap E p y)
  rw [R.norm_mul, (R.ramification (placeAbove E p)).1, Nat.cast_ofNat, two_mul] at h
  have hc := R.axis.order_conj y
  have hm := (topologicalData R.axis.w).ord_mul y.ne_zero (R.axis.plane.conj y).ne_zero
  rw [hc] at hm
  have hh := hm.symm.trans h
  change (topologicalData p).ord (normMap E p y) = _
  omega

local instance (q : FinitePlace E) : NeZero (2 : FiniteCompletion E q) := by
  constructor
  simpa only [map_ofNat] using (map_ne_zero (algebraMap E (FiniteCompletion E q))).mpr
    (two_ne_zero : (2 : E) ≠ 0)

variable {s : Shape} {D : RealData.{w} s} {P : Problem D} {u₀ : InfinitePlace K}
  {n : ℕ} {i : s.I} {T : CentralTests s K}

/-- The character with its restriction to the given real base and its exact
local correction using the determinant norm on the selected completion. -/
theorem globalize (ht : NumberField.Units.torsionOrder E = 2)
    (h : Balanced P u₀ T n) (hi : s.kind i = .orthogonal) (hs : T.Signs hi) :
    ∃ χ : HeckeCharacter E, Realized (exponents P u₀ (places K E) n i) R.axis χ ∧
      (∀ x : Ideles K, χ.onIdeles (ideleInclusion x) = 1) ∧
      (∀ y, χ.finiteComponent R.axis.w y = T.correction hi R.norm (R.axis.plane.ratio y)) ∧
      ∀ z, T.correction hi R.norm (T.localization hi R.axis.plane hs z) = T.finitePart i z := by
  obtain ⟨χ, hχ, hloc⟩ := globalize_balanced (places K E) R.axis R.norm ht h hi hs
  refine ⟨χ, hχ, ?_, hloc⟩
  intro x
  have hx : ideleConj (ideleInclusion (L := E) x) = ideleInclusion x :=
    (fixed_iff K _).mpr ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := (fixed_iff (NumberField.maximalRealSubfield E) _).mp hx
  rw [← hz, hχ.real]

end Radical
end Langlands.Endoscopy.Real.ProductGlobalization.CM
