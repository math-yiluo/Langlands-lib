import Langlands.Stabilization.Local.CompactExtensionProof
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Extending a continuous character through a norm -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor.GlobalLift

local notation "Z" => Additive ℂˣ

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Factor an additive character through a homomorphism on which it kills the kernel. -/
theorem factor_character (P : X →+ Y) (f : X →+ Z) (hf : ∀ x, P x = 0 → f x = 0) :
    ∃ t : Y →+ Z, ∀ x, t (P x) = f x := by
  let : DivisibleBy Z ℕ := Langlands.Topology.complexUnitsDivisibleByNat
  let : DivisibleBy Z ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let g := P.rangeRestrict
  have hk : g.ker ≤ f.ker := fun x hx => hf x (congrArg Subtype.val hx)
  let l := g.liftOfSurjective P.rangeRestrict_surjective ⟨f, hk⟩
  obtain ⟨t, ht⟩ := (Module.Baer.of_divisible Z).extension_property_addMonoidHom
    P.range.subtype Subtype.val_injective l
  refine ⟨t, fun x => (DFunLike.congr_fun ht (g x)).trans ?_⟩
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

variable [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y]

/-- Compact character extension in additive notation. -/
private theorem compact_character [CompactSpace X] [CompactSpace Y]
    (i : X →+ Y) (hi : Continuous i) (hi' : Function.Injective i)
    (f : X →+ Z) (hf : Continuous f) :
    ∃ t : Y →+ Z, Continuous t ∧ ∀ x, t (i x) = f x := by
  let j : Multiplicative X →ₜ* Multiplicative Y := ⟨i.toMultiplicative, hi⟩
  let χ : Multiplicative X →ₜ* ℂˣ := ⟨f.toMultiplicativeLeft, hf⟩
  have : T2Space (Multiplicative X) := inferInstanceAs (T2Space X)
  have : T2Space (Multiplicative Y) := inferInstanceAs (T2Space Y)
  have : CompactSpace (Multiplicative X) := inferInstanceAs (CompactSpace X)
  have : CompactSpace (Multiplicative Y) := inferInstanceAs (CompactSpace Y)
  obtain ⟨ψ, hψ⟩ := (Stabilization.Local.CompactExtension.extend j χ).mpr (by
    intro x hx
    have hj : Function.Injective j := hi'
    rw [hj (hx.trans (map_one j).symm), map_one])
  exact ⟨ψ.toMonoidHom.toAdditiveRight, ψ.continuous, fun x =>
    congrArg Additive.ofMul (DFunLike.congr_fun hψ (Multiplicative.ofAdd x))⟩

variable [SigmaCompactSpace X]

/-- Recover continuity of a factor on the part of the image in a compact subgroup.
Only the preimage of this compact part enters the open mapping theorem. -/
private theorem compact_part (P : X →+ X) (hp : Continuous P)
    (hc : IsClosed (P.range : Set X)) (K : AddSubgroup X) (hk : IsCompact (K : Set X))
    (j : X →+ X) (hj : Continuous j) (hjK : ∀ x, j x ∈ K) (hjr : ∀ x ∈ K, j x = x)
    (t : X →+ Z) (ht : Continuous (t.comp P)) :
    ∃ l : X →+ Z, Continuous l ∧ ∀ x ∈ K, x ∈ P.range → l x = t x := by
  let H := K ⊓ P.range
  let U := K.comap P
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have : CompactSpace H := isCompact_iff_compactSpace.mp (hk.inter_right hc)
  have : SigmaCompactSpace U := (hk.isClosed.preimage hp).sigmaCompactSpace
  let p : U →+ H := (P.comp U.subtype).codRestrict H (fun x => ⟨x.property, x.val, rfl⟩)
  have hpc : Continuous p := (hp.comp continuous_subtype_val).subtype_mk _
  have hps : Function.Surjective p := by
    rintro ⟨y, hy, x, rfl⟩
    exact ⟨⟨x, hy⟩, rfl⟩
  let i : H →+ K := AddSubgroup.inclusion inf_le_left
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hi' : Function.Injective i := fun _ _ e => Subtype.ext (congrArg (fun z : K => z.val) e)
  have hg : Continuous (t.comp H.subtype) :=
    ((p.isOpenMap_of_sigmaCompact hps hpc).isQuotientMap hpc hps).continuous_iff.mpr
      (ht.comp continuous_subtype_val)
  obtain ⟨v, hv, hv'⟩ := compact_character i hi hi' (t.comp H.subtype) hg
  refine ⟨v.comp (j.codRestrict K hjK), hv.comp (hj.subtype_mk _), fun x hx hy => ?_⟩
  exact (congrArg v (show (j.codRestrict K hjK) x = i ⟨x, hx, hy⟩ from
    Subtype.ext (hjr x hx))).trans (hv' ⟨x, hx, hy⟩)

omit [IsTopologicalAddGroup Y] [T2Space Y] in
/-- Suppose `d` records a discrete component, `K` is a compact retract and `P r`
induces the identity modulo `K` on the image of `P` with zero discrete component.
Then a character killing the kernel of `P` factors continuously through `P`. -/
theorem continuous_factor_character [DiscreteTopology Y] (P : X →+ X) (hp : Continuous P)
    (hc : IsClosed (Set.range P)) (K : AddSubgroup X) (hk : IsCompact (K : Set X))
    (j : X →+ X) (hj : Continuous j) (hjK : ∀ x, j x ∈ K) (hjr : ∀ x ∈ K, j x = x)
    (d : X →+ Y) (hd : Continuous d) (r : X →+ X) (hr : Continuous r)
    (hrP : ∀ x ∈ Set.range P, d x = 0 → x - P (r x) ∈ K)
    (f : X →+ Z) (hf : Continuous f) (hfP : ∀ x, P x = 0 → f x = 0) :
    ∃ t : X →+ Z, Continuous t ∧ ∀ x, t (P x) = f x := by
  obtain ⟨t, ht⟩ := factor_character P f hfP
  have htp : t.comp P = f := AddMonoidHom.ext ht
  obtain ⟨a, ha, hat⟩ := compact_part P hp hc K hk j hj hjK hjr t (by rwa [htp])
  let b := a + (f - a.comp P).comp r
  have hb : Continuous b := ha.add ((hf.sub (ha.comp hp)).comp hr)
  have hbt (x : X) (hx : x ∈ P.range) (hx' : d x = 0) : b x = t x := by
    have h := hat (x - P (r x)) (hrP x hx hx') (P.range.sub_mem hx ⟨r x, rfl⟩)
    rw [map_sub, map_sub, ht] at h
    change a x + (f (r x) - a (P (r x))) = t x
    rw [sub_eq_iff_eq_add.mp h]
    abel
  obtain ⟨z, hz⟩ := factor_character (d.comp P) (f - b.comp P) (by
    intro x hx
    exact sub_eq_zero.mpr ((ht x).symm.trans (hbt (P x) ⟨x, rfl⟩ hx).symm))
  have hz' : Continuous z := continuous_of_discreteTopology
  refine ⟨z.comp d + b, (hz'.comp hd).add hb, fun x => ?_⟩
  exact (congrArg (· + b (P x)) (hz x)).trans (sub_add_cancel (f x) (b (P x)))

end Langlands.Endoscopy.TwistedTransferFactor.GlobalLift
