import Langlands.Ngo.Local.PicardComponentNaturality
import Langlands.Ngo.Local.PicardComponentTransportProof

/-! # Proof of the point and Frobenius formulas on Picard components -/

noncomputable section

open Langlands.GroupScheme.Loop Langlands.Topology

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Multiplicative Representation

universe u v r t q

private theorem finite_central_kernel {K : Type v} [Field K] (D : BasedDatum.{u,v,v})
    {I : Type t} [Group I] (π : I →* D.datum.weylGroup) (j : CentreTorsionEquiv D π K)
    {X Y : Type*} [Group X] [Group Y] (g : X →* Y)
    (e : X ≃* Multiplicative (cocharacterRep D π).Coinvariants)
    (hc : Function.MulExact (e.symm.toMonoidHom.comp (centreToCoinvariants D π j)) g) :
    Finite g.ker := by
  let T := Submodule.torsion ℤ (cocharacterRep D π).Coinvariants
  have : Module.Finite ℤ (cocharacterRep D π).Coinvariants :=
    Module.Finite.of_surjective _ (Coinvariants.mk_surjective (cocharacterRep D π))
  have : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have mem (x : g.ker) : (e x.val).toAdd ∈ T := by
    obtain ⟨z, hz⟩ := (hc x.val).mp x.property
    rw [← hz, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.apply_symm_apply]
    exact (j (centreToFixed D π K z)).toAdd.property
  refine Finite.of_injective (fun x : g.ker => (⟨_, mem x⟩ : T)) ?_
  intro x y h
  exact Subtype.ext (e.injective (congrArg (fun t : T => ofAdd t.val) h))

private theorem quotient_bijective {X Y : Type*} [Group X] [Group Y] (g : X →* Y)
    (hg : Function.Surjective g) [Finite g.ker] (U : X →* X) (V : Y →* Y)
    (hu : Function.Bijective U) (hv : ∀ x, V (g x) = g (U x)) :
    Function.Bijective V := by
  have hk (x : g.ker) : g (U x.val) = 1 := by
    rw [← hv, show g x.val = 1 from x.property, map_one]
  let u : g.ker → g.ker := fun x => ⟨_, hk x⟩
  have hi : Function.Injective u :=
    fun _ _ h => Subtype.ext (hu.1 (congrArg Subtype.val h))
  constructor
  · intro y z hyz
    obtain ⟨x, rfl⟩ := hg y
    obtain ⟨x', rfl⟩ := hg z
    have h : g (U (x / x')) = 1 := by
      rw [← hv, map_div, map_div]
      exact div_eq_one.mpr hyz
    obtain ⟨w, hw⟩ := Finite.surjective_of_injective hi ⟨_, h⟩
    apply div_eq_one.mp
    rw [← map_div, ← show w.val = x / x' from hu.1 (congrArg Subtype.val hw)]
    exact w.property
  · intro y
    obtain ⟨x, rfl⟩ := hg y
    obtain ⟨z, rfl⟩ := hu.2 x
    exact ⟨g z, hv z⟩

set_option maxHeartbeats 800000 in
theorem picardComponentNaturality : PicardComponentNaturalityStatement.{u,v,r,t,q} := by
  intro K L _ _ _ _ _ _ _ D I _ θ π C _ _ ρ y ht J G _ _ _ _ _ _ i P Q'
    A H B _ _ p hp g X Y u₀ Pts M hg l f j e hpair c a d w₀ he hc
  let : TopologicalSpace H := P.geometricTopology
  let : TopologicalSpace B := Q'.geometricTopology
  constructor
  · intro b s hrel w π' hπ' y' f' j' hpair' c' a'
    obtain ⟨_, m, _, hm, hf, _, hz⟩ := (hrel w π' hπ').2 f j f' j' hpair hpair'
    let e' := e.trans m.toMultiplicative
    have hu (x) : e' (u₀ x) = f' (w₀ x) := by
      change m.toMultiplicative (e (u₀ x)) = _
      rw [he]
      exact congrArg ofAdd (hf _).symm
    have hd (n) : e'.symm (a' (ofAdd (w.val.coweightMap n))) = d (ofAdd n) := by
      apply e'.injective
      rw [e'.apply_symm_apply]
      change _ = m.toMultiplicative (e (e.symm (a (ofAdd n))))
      rw [e.apply_symm_apply]
      exact congrArg ofAdd (hm n).symm
    have hzc (z) : e'.symm (c' z) = e.symm (c z) := by
      apply e'.injective
      rw [e'.apply_symm_apply]
      change _ = m.toMultiplicative (e (e.symm (c z)))
      rw [e.apply_symm_apply]
      exact congrArg ofAdd (hz z)
    refine ⟨e', ⟨hu, hd, fun n => congrArg g (hd n), hzc, ?_⟩, ?_⟩
    · have eq : e'.symm.toMonoidHom.comp c' = e.symm.toMonoidHom.comp c :=
        MonoidHom.ext hzc
      rw [eq]
      exact hc
    · intro e'' he''
      have hs : Function.Surjective u₀ :=
        (componentProjection_surjective H).comp (picardLoop_surjective J ht)
      apply MulEquiv.ext
      intro x
      obtain ⟨z, rfl⟩ := hs x
      exact (he''.1 z).trans (hu z).symm
  · intro hfrob Γ _ N _ iN F τ hτ k φ hφ b hi hb hQ S R hS hR
    obtain ⟨E, _, Z, hE, _, hZ, hS', _, hz⟩ :=
      hfrob Γ N iN F τ hτ k φ hφ b hi hb hQ S hS f j hpair
    let act := inertiaCoinvariantAction N F τ
    let m := (E.trans act).trans E.symm
    have hm (x : M) : E (m x) = act (E x) := E.apply_symm_apply _
    have hloop (x) : f (w₀ (R x)) = m (f (w₀ x)) := by
      apply E.injective
      rw [hm, hR]
      exact hS' _
    have hcentre (z) : c (mapDiagonalComponents k Z z) = m (c z) := by
      apply E.injective
      rw [hm]
      exact hz z
    obtain ⟨U, V, hU, hV, heU, hcU, _, _, _, hcontinuous⟩ :=
      picardComponentTransport ht J G P Q' p hp hg D π π j j e e hc hc
        (fun x => f (w₀ x)) (fun x => f (w₀ x)) he he R m.toMonoidHom
        (mapDiagonalComponents k Z) hloop hcentre
    have hbu : Function.Bijective U := by
      have eq : U = ((e.trans m).trans e.symm).toMonoidHom := by
        apply MonoidHom.ext
        intro x
        apply e.injective
        exact (heU x).trans (e.apply_symm_apply (m (e x))).symm
      rw [eq]
      exact ((e.trans m).trans e.symm).bijective
    have : Finite g.ker := finite_central_kernel D π j g e hc
    have hbv := quotient_bijective g hg U V hbu hV
    refine ⟨MulEquiv.ofBijective U hbu, MulEquiv.ofBijective V hbv, Z, hU, hV, hZ, hcU,
      ?_, hcontinuous⟩
    intro F' hF' n
    have eq : (QuotientGroup.mk F : Γ ⧸ N) = QuotientGroup.mk F' := QuotientGroup.eq.mpr hF'
    have eval : act (E (a (ofAdd n))) = E (a (ofAdd (τ F' n))) := by
      change act (E (ofAdd (Coinvariants.mk (cocharacterRep D π) n))) =
        E (ofAdd (Coinvariants.mk (cocharacterRep D π) (τ F' n)))
      rw [hE, hE]
      exact congrArg (fun γ => ofAdd (τ.quotientToCoinvariants N γ
        (Coinvariants.mk (τ.comp N.subtype) n))) eq
    have dn : U (d (ofAdd n)) = d (ofAdd (τ F' n)) := by
      apply e.injective
      rw [heU]
      change m (e (e.symm (a (ofAdd n)))) = e (e.symm (a (ofAdd (τ F' n))))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact E.injective ((hm _).trans eval)
    exact ⟨dn, (hV _).trans (congrArg g dn)⟩

end Langlands.Ngo.Local
