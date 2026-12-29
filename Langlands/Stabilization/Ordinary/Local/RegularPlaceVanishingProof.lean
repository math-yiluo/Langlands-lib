import Langlands.Stabilization.Ordinary.Local.RegularPlaceVanishing
import Langlands.Stabilization.Ordinary.Local.RegularNormTensorProof
import Langlands.Stabilization.Ordinary.Local.FullPlaceApproximationProof
import Langlands.Stabilization.Ordinary.Local.TorusTruncationProof
import Langlands.Stabilization.Ordinary.Local.TorusValuationsProof
import Langlands.Stabilization.Ordinary.Local.FullPlaceVanishingProof
import Langlands.ClassFieldTheory.Local.LocalRelativeClassFormationProof
import Langlands.ClassFieldTheory.Global.FundamentalClassProof

/-! # A regular auxiliary norm with the prescribed boundedness -/

open CategoryTheory Langlands.Tate Langlands.Global Filter Topology
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm FundamentalClass

universe u v w z

private theorem completion_accumulates {F : Type u} [Field F] [NumberField F]
    (v : FinitePlace F) : NeBot (𝓝[≠] (0 : v.adicCompletion F)) := by
  have ht : Tendsto (padicMap v) (𝓝[≠] (0 : Padic (residuePrime v))) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuous_padicMap v).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {(0 : Padic (residuePrime v))}ᶜ) (a := 0))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (map_ne_zero (padicMap v)).mpr hx
  exact ht.neBot

set_option maxHeartbeats 1200000 in
theorem regularPlaceVanishing : RegularPlaceVanishingStatement.{u,v,w,z} := by
  intro F E _ _ _ _ _ _ _ V S M D _ P Q U hq hu hpq hpu hqu
    T R _ _ _ _ _ _ t b hP hQ hU hb hs hsupport
  let I : ∀ (p : ℕ) [Fact p.Prime], InvariantFamily.{u,u} p :=
    fun p [_] => Classical.choose (localRelativeClassFormation.{u} p)
  have hI (p : ℕ) [Fact p.Prime] := Classical.choose_spec (localRelativeClassFormation.{u} p)
  have hi (p : ℕ) [Fact p.Prime] : (I p).RelativeClassFormation := (hI p).2.1
  obtain ⟨c, _, _, _, hcompat⟩ := fundamentalClass_exists I
    (fun p [_] => ⟨hi p, (hI p).1⟩)
  let : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  intro ι _ φ hφ hc A B hB hreg e k he hk hneg hsum
  let : FiniteDimensional (P.v.adicCompletion F) (P.w.1.adicCompletion E) :=
    FiniteExtension.local_finite P.v P.w.1
  let : CharZero (P.w.1.adicCompletion E) :=
    charZero_of_injective_algebraMap (algebraMap E (P.w.1.adicCompletion E)).injective
  let := completion_accumulates P.v
  have hd : Function.Bijective P.dec := (uniquePlaceCompletionAutEquiv P.w P.unique).symm.bijective
  obtain ⟨ha, hdense, hiA, y, hy⟩ := (regularNormTensor (P.v.adicCompletion F)
    (P.w.1.adicCompletion E) _ P.dec hd M D P.q T t).2 ι φ hφ hc
      (fun d => (hP.2.1 d).continuousAt)
  have hy' := fullPlaceApproximation F E M D P T t hP.2.1 y
  obtain ⟨_, ha', a, rfl⟩ := mem_closure_iff.mp hy' A ha hy
  obtain ⟨z, hz, hz'⟩ := torusTruncation F E V S hs D R b hsupport a
  let Z := {w : FinitePlace E // Outside V w} → D.V
  let : TopologicalSpace Z := ⊥
  let : DiscreteTopology Z := ⟨rfl⟩
  let : IsTopologicalAddGroup Z := isTopologicalAddGroup_of_discreteTopology
  let L : (adelic D).ρ.invariants →+ R × Z := b.prod (outsideValues D V)
  obtain ⟨hconst, haway, hins⟩ := torusValuations F E V D
  have retained (W : FullPlace M) (hw : W.Retained S t b) : W.Retained S t L := by
    have hv := hs _ hw.1
    rw [finitePlacesAbove_under] at hv
    exact ⟨hw.1, hw.2.1, fun a => Prod.ext (hw.2.2 a) (hins M W hv a)⟩
  have hcont (d : D) : Continuous (fun x : Ideles E =>
      L (normToInvariants (adelic D) (TorusNorm.pure D x d))) :=
    (hb d).prodMk (hconst d).continuous
  have hzL (x : Ideles E) (hx : away V S x) (d : D) :
      L (normToInvariants (adelic D) (TorusNorm.pure D x d)) = 0 :=
    Prod.ext (hsupport x hx.1 hx.2.1 d) (haway S x hx d)
  have hb' : IsOpen (B ×ˢ ({0} : Set Z)) := hB.prod (isOpen_discrete _)
  refine fullPlaceVanishing F E I c hcompat hi V S M D P Q U hq hu hpq hpu hqu
    T (R × Z) t L (retained P hP) (retained Q hQ) (retained U hU) hcont hzL
    A _ ha hdense hiA hb' ⟨z, ?_, hz'⟩ e (k ∘ Prod.fst) he
    (hk.comp continuous_fst.continuousOn (fun _ hr => hr.1)) hneg ?_
  · change b (normToInvariants (adelic D) z) ∈ B
    rw [hz]
    exact hreg _ ha'
  · rintro x hx y hy z hz r hr ⟨a, ha⟩
    obtain ⟨r, s⟩ := r
    change (P.readAt t (principal D a), Q.readAt t (principal D a), U.readAt t (principal D a),
      b (principal D a), outsideValues D V (principal D a)) = (x, y, z, r, s) at ha
    simp only [Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := ha
    exact hsum a hr.2 hx hy hz

end Langlands.Stabilization.Ordinary.Local
