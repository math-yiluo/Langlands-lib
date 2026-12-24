import Langlands.Endoscopy.Rigid.Global.Gerbe
import Langlands.Endoscopy.Rigid.Global.GlobalVanishingStatement
import Langlands.GroupTheory.CocycleExtensionBijective

/-! # Comparing representatives of a global rigid extension class

Kaletha, *Global rigid inner forms*, beginning of §3.6. The difference
of two comparisons is measured by a continuous crossed homomorphism.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.PExtension

open Galois NormalizedTwoCocycle

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {ξ : BandH2 ι} {E D B : PExtension ι}

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "A" => P ι (AlgebraicClosure F)

/-- A continuous isomorphism inducing the identity on the band and the Galois group. -/
structure Iso (E D : PExtension ι) where
  map : E.carrier ≃ₜ* D.carrier
  map_incl : ∀ p, map (E.incl p) = D.incl p
  proj_map : ∀ x, D.proj (map x) = E.proj x

/-- Inverse isomorphism of extensions. -/
def Iso.symm (e : Iso E D) : Iso D E where
  map := e.map.symm
  map_incl p := by rw [← e.map_incl, e.map.symm_apply_apply]
  proj_map y := by rw [← e.proj_map, e.map.apply_symm_apply]

/-- Composite isomorphism of extensions. -/
def Iso.trans (e : Iso E D) (f : Iso D B) : Iso E B where
  map := e.map.trans f.map
  map_incl p := (congrArg f.map (e.map_incl p)).trans (f.map_incl p)
  proj_map x := (f.proj_map _).trans (e.proj_map x)

private def asGroupExtension (E : PExtension ι) : GroupExtension A E.carrier Γ :=
  ⟨E.incl.toMonoidHom, E.proj.toMonoidHom, E.injective_incl, E.range_incl, E.surjective_proj⟩

/-- Recover an extension from the normalized factor set of its section. -/
def Iso.ofSection (c : BandCocycle ι) (s : Γ → E.carrier) (hs : Continuous s)
    (hp : ∀ σ, E.proj (s σ) = σ)
    (hc : ∀ σ τ, s σ * s τ * (s (σ * τ))⁻¹ = E.incl (c.val (σ, τ))) : Iso c.extension E := by
  have hmul (σ τ : Γ) : s σ * s τ = E.incl (c.val (σ, τ)) * s (σ * τ) :=
    (mul_inv_eq_iff_eq_mul.mp (hc σ τ))
  have h1 : s 1 = 1 := by
    have h := hmul 1 1
    rw [one_mul, c.val.one_left, map_one, one_mul] at h
    exact mul_right_cancel (h.trans (one_mul _).symm)
  have hmove (σ : Γ) (p : A) : s σ * E.incl p = E.incl (σ • p) * s σ := by
    have h := E.conj_incl (s σ) p
    rw [hp] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  let f : c.val.Extension →* E.carrier :=
    { toFun := fun x => E.incl x.left * s x.right
      map_one' := by rw [Extension.one_left, Extension.one_right, h1, map_one, one_mul]
      map_mul' := fun x y => by
        rw [Extension.mul_left, Extension.mul_right, map_mul, map_mul,
          mul_assoc (E.incl x.left) (s x.right), ← mul_assoc (s x.right), hmove]
        simp only [mul_assoc, hmul] }
  have hi (p : A) : f (Extension.inl c.val p) = E.incl p := by
    change E.incl p * s 1 = _
    rw [h1, mul_one]
  have hp' (x : c.val.Extension) : E.proj (f x) = x.right := by
    change E.proj (E.incl x.left * s x.right) = _
    rw [map_mul, E.proj_incl, hp, one_mul]
  let e := Extension.mulEquivOfGroupExtension E.asGroupExtension (φ := MonoidHom.id Γ)
    Function.bijective_id f hp' hi
  have he : Continuous e := (E.incl.continuous.comp (Extension.continuous_left c.val)).mul
    (hs.comp (Extension.continuous_right c.val))
  letI : CompactSpace c.val.Extension := c.extension.compactSpace
  let t := e.toEquiv.toHomeomorphOfContinuousClosed he he.isClosedMap
  exact ⟨⟨e, he, t.symm.continuous⟩, hi, hp'⟩

theorem Represents.nonempty_iso (hE : E.Represents ξ) (hD : D.Represents ξ) : Nonempty (Iso E D) := by
  obtain ⟨c, s, hc, hs, hp, hfac⟩ := hE
  obtain ⟨d, t, hd, ht, hq, hfac'⟩ := hD
  obtain ⟨m, hi, hm⟩ := BandCocycle.exists_equiv (hc.trans hd.symm)
  let e : Iso c.extension d.extension := ⟨m, hi, hm⟩
  exact ⟨((Iso.ofSection (E := E) c s hs hp hfac).symm.trans e).trans
    (Iso.ofSection (E := D) d t ht hq hfac')⟩

/-- A choice of isomorphism between any two representatives of one class. -/
def Represents.iso (hE : E.Represents ξ) (hD : D.Represents ξ) : Iso E D :=
  (hE.nonempty_iso hD).some

/-- Two isomorphisms differ by a continuous crossed homomorphism on the quotient. -/
theorem Iso.difference (e f : Iso E D) (hE : E.Represents ξ) :
    ∃ b : Γ → A, Continuous b ∧ (∀ σ τ, b (σ * τ) = b σ * σ • b τ) ∧
      ∀ x, f.map x = D.incl (b (E.proj x)) * e.map x := by
  obtain ⟨a, ha, hm⟩ := D.liftDifference f.map.continuous e.map.continuous
    (fun x => (f.proj_map x).trans (e.proj_map x).symm)
  change ∀ x, f.map x = D.incl (a x) * e.map x at hm
  have ha_mul (x y : E.carrier) : a (x * y) = a x * E.proj x • a y := by
    have ht := D.conj_incl (e.map x) (a y)
    rw [e.proj_map] at ht
    apply D.injective_incl
    apply mul_right_cancel (b := e.map (x * y))
    rw [← hm, map_mul f.map, hm x, hm y, map_mul D.incl, ← ht, map_mul e.map]
    simp only [mul_assoc, inv_mul_cancel_left]
  have ha_incl (p : A) : a (E.incl p) = 1 := by
    have h := hm (E.incl p)
    rw [f.map_incl, e.map_incl] at h
    exact D.injective_incl (by rw [map_one]; exact mul_right_cancel (h.symm.trans (one_mul _).symm))
  obtain ⟨_, s, _, hs, hp, _⟩ := hE
  have hfac (x : E.carrier) : a (s (E.proj x)) = a x := by
    have hx : x * (s (E.proj x))⁻¹ ∈ E.incl.toMonoidHom.range := by
      rw [E.range_incl, MonoidHom.mem_ker]
      change E.proj (x * (s (E.proj x))⁻¹) = 1
      rw [map_mul, map_inv, hp, mul_inv_cancel]
    obtain ⟨p, hp'⟩ := hx
    have he : E.incl p * s (E.proj x) = x := by
      change E.incl p = _ at hp'
      rw [hp', inv_mul_cancel_right]
    calc
      _ = a (E.incl p * s (E.proj x)) := by
        rw [ha_mul, ha_incl, E.proj_incl, one_smul, one_mul]
      _ = _ := congrArg a he
  refine ⟨fun σ => a (s σ), ha.comp hs, fun σ τ => ?_, fun x => by
    dsimp only
    rw [hfac, ← hm]⟩
  have h := hfac (s σ * s τ)
  rw [map_mul, hp, hp, ha_mul, hp] at h
  exact h

/-- Under global vanishing all comparisons differ by conjugation by the band. -/
theorem Iso.conjugate (e f : Iso E D) (hE : E.Represents ξ) (hv : GlobalBandH1Vanishes ι) :
    ∃ p : A, ∀ x, f.map x = (D.incl p)⁻¹ * e.map x * D.incl p := by
  obtain ⟨b, hb, hm, he⟩ := e.difference f hE
  obtain ⟨p, hp⟩ := hv b hb hm
  refine ⟨p, fun x => ?_⟩
  have h := D.conj_incl (e.map x) p
  rw [e.proj_map] at h
  rw [he, hp, map_mul, map_inv, mul_assoc, ← h, inv_mul_cancel_right, mul_assoc]

end Langlands.Endoscopy.Rigid.Global.PExtension
