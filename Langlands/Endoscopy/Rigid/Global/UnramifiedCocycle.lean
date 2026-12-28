import Langlands.Endoscopy.Rigid.Global.UnramifiedPoints
import Langlands.Endoscopy.Rigid.InflationRestrictionProof

/-! # Inflation from the unramified quotient on cocycles -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open TwistedConjugacy

universe u t

variable {k L : Type u} [Field k] [Field L] [Algebra k L] [IsGalois k L]
  {H : Type t} [Group H] [MulDistribMulAction Gal(L/k) H]
  (D : Subgroup Gal(L/k)) [D.Normal] (U : Subgroup H)

/-- Locally constant cocycles on the quotient with values in a prescribed
subgroup. The cocycle identity is tested on all lifts in the Galois group. -/
structure QuotientCocycle where
  val : Gal(L/k) ⧸ D → H
  continuous : IsLocallyConstant val
  mem : ∀ x, val x ∈ U
  mul : ∀ σ τ : Gal(L/k), val ↑(σ * τ) = val ↑σ * σ • val ↑τ

variable {D U} (W : UExtension k L) (Z : Subgroup H)

namespace QuotientCocycle

variable (c : QuotientCocycle D U)

/-- Inflation from the quotient to the local Galois group. -/
def galois : Cocycle Gal(L/k) H := ⟨fun σ => c.val ↑σ, c.mul⟩

omit [IsGalois k L] [D.Normal] in
theorem galois_locallyConstant : IsLocallyConstant c.galois.val :=
  c.continuous.comp_continuous QuotientGroup.continuous_mk

/-- Inflation along the composite of the gerbe projection and the quotient map. -/
def inflate : Rigid.RigidCocycle W H Z :=
  ⟨Rigid.inflateCocycle W c.galois, isRigidCocycle_inflateCocycle W _ c.galois_locallyConstant⟩

omit [D.Normal] in
theorem inflate_apply (w : W.carrier) :
    (c.inflate W Z).val.val w = c.val ↑(W.proj w) := rfl

theorem inflate_trivial (w : W.carrier) (hw : W.proj w ∈ D) :
    (c.inflate W Z).val.val w = 1 := by
  rw [inflate_apply, (QuotientGroup.eq_one_iff _).mpr hw]
  exact Rigid.cocycle_one c.galois

omit [IsGalois k L] in
theorem fixed (σ : Gal(L/k)) (hσ : σ ∈ D) (x : Gal(L/k) ⧸ D) : σ • c.val x = c.val x := by
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective x
  have e := c.mul σ τ
  have e1 : c.val 1 = 1 := Rigid.cocycle_one c.galois
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hσ, one_mul, e1, one_mul] at e
  exact e.symm

end QuotientCocycle

variable (D U) {Z}

/-- Descent criterion on actual rigid cocycles, prior to dividing by coboundaries. -/
theorem exists_quotientCocycle_iff (z : Rigid.RigidCocycle W H Z) :
    (∃ c : QuotientCocycle D U, c.inflate W Z = z) ↔
      (∀ w, W.proj w ∈ D → z.val.val w = 1) ∧ ∀ w, z.val.val w ∈ U := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.inflate_trivial W Z, fun w => c.mem ↑(W.proj w)⟩
  rintro ⟨hD, hU⟩
  obtain ⟨a, ha, ea⟩ := exists_inflateCocycle_eq W z fun x => hD _ (by rw [W.proj_incl]; exact D.one_mem)
  have hval (w : W.carrier) : a.val (W.proj w) = z.val.val w :=
    congrArg (fun f => f.val w) ea
  have hone (σ : Gal(L/k)) (hσ : σ ∈ D) : a.val σ = 1 := by
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    exact (hval w).trans (hD w hσ)
  have he (σ τ : Gal(L/k)) (hst : (σ : Gal(L/k) ⧸ D) = ↑τ) : a.val σ = a.val τ := by
    have hm : σ⁻¹ * τ ∈ D := by
      apply (QuotientGroup.eq_one_iff _).mp
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hst, inv_mul_cancel]
    exact (show a.val τ = a.val σ from calc
      a.val τ = a.val (σ * (σ⁻¹ * τ)) := by rw [mul_inv_cancel_left]
      _ = a.val σ := by rw [a.property, hone _ hm, smul_one, mul_one]).symm
  choose s hs using (QuotientGroup.mk_surjective : Function.Surjective
    (QuotientGroup.mk : Gal(L/k) → Gal(L/k) ⧸ D))
  let b : Gal(L/k) ⧸ D → H := fun x => a.val (s x)
  have hb (σ : Gal(L/k)) : b ↑σ = a.val σ := he _ _ (hs _)
  have hc : IsLocallyConstant b := by
    intro T
    rw [← (QuotientGroup.isQuotientMap_mk D).isCoinducing.isOpen_preimage,
      ← Set.preimage_comp, show b ∘ QuotientGroup.mk = a.val from funext hb]
    exact ha T
  have hm (x : Gal(L/k) ⧸ D) : b x ∈ U := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨w, rfl⟩ := W.surjective_proj σ
    rw [hb, hval]
    exact hU _
  refine ⟨⟨b, hc, hm, fun σ τ => by rw [hb, hb, hb, a.property]⟩, ?_⟩
  exact Subtype.ext (Subtype.ext (funext fun w => (hb (W.proj w)).trans (hval w)))

section Arithmetic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.GaloisPointComparison NumberField IsDedekindDomain
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))
  {A G : GroupScheme (Spec (CommRingCat.of F))} (i : A ⟶ G)
  {S : Finset (HeightOneSpectrum (𝓞 F))}
  (M : IntegralModel ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) F G) (hw : w ∉ S)

private theorem descend_at_place {v : Place F}
    (V : UExtension (Completion v) (AlgebraicClosure (Completion v)))
    {B : Type u} [Group B] [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) B]
    {C : Subgroup B} (z : Rigid.RigidCocycle V B C)
    (N : Subgroup Gal(AlgebraicClosure (Completion v)/Completion v)) [N.Normal] (P : Subgroup B)
    (hn : ∀ t, V.proj t ∈ N → z.val.val t = 1) (hp : ∀ t, z.val.val t ∈ P) :
    ∃ c : QuotientCocycle N P, c.inflate V C = z :=
  (exists_quotientCocycle_iff N P V z).mpr ⟨hn, hp⟩

/-- The subgroup at a finite place on which the local band takes values. -/
abbrev finiteCenter :=
  pointSubgroup (AlgebraicClosure (Completion (.inr w : Place F))) (atCompletion (.inr w) i)

variable (V : UExtension (Completion (.inr w : Place F))
  (AlgebraicClosure (Completion (.inr w : Place F))))

/-- Inflation into the quotient by central coboundaries, retaining cocycle data. -/
def unramifiedInflation (c : QuotientCocycle (placeInertia w) (unramifiedPoints w M hw)) :
    Quotient (centralSetoid V (finiteCenter w i)) :=
  Quotient.mk _ (c.inflate V (finiteCenter w i))

/-- Membership in the image is a test on a representative modulo central
coboundaries. It imposes integrality and triviality on the full preimage of inertia. -/
theorem mem_unramifiedInflation_iff (x : Quotient (centralSetoid V (finiteCenter w i))) :
    x ∈ Set.range (unramifiedInflation w i M hw V) ↔
      ∃ z : Rigid.RigidCocycle V _ (finiteCenter w i),
        Quotient.mk (centralSetoid V (finiteCenter w i)) z = x ∧
        (∀ t, V.proj t ∈ placeInertia w → z.val.val t = 1) ∧
        ∀ t, z.val.val t ∈ unramifiedPoints w M hw := by
  have hn : (show Subgroup Gal(AlgebraicClosure (Completion (.inr w : Place F))/
      Completion (.inr w : Place F)) from placeInertia w).Normal := placeInertia_normal w
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.inflate V (finiteCenter w i), rfl, c.inflate_trivial V (finiteCenter w i),
      fun t => c.mem ↑(V.proj t)⟩
  · rintro ⟨z, hz, h₁, h₂⟩
    obtain ⟨c, rfl⟩ := descend_at_place V z (placeInertia w) (unramifiedPoints w M hw) h₁ h₂
    exact ⟨c, hz⟩

end Arithmetic

end Langlands.Endoscopy.Rigid.Global
