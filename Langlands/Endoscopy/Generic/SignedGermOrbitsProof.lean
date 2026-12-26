import Langlands.Endoscopy.Generic.SignedGermOrbits
import Langlands.Endoscopy.Generic.SignedOrbitModulusProof
import Langlands.Endoscopy.Generic.SignedOrbitSectionProof
import Langlands.Endoscopy.Tempered.OrbitalSeparationProof

/-! # Separation and homogeneity of the nilpotent orbital terms -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered MulAction
universe h o k

/-- The commutator rank `signedOrbitDimension` is constant on orbits. -/
private theorem rank_on_orbit {F E T : Type} {H : Type h} [Field F] [Field E] [Algebra F E]
    [AddCommGroup T] [Module F T] [Group H] [MulAction H T] {n : ℕ}
    (ι : H →* GeneralLinear n E) (i : T →ₗ[F] Matrix (Fin n) (Fin n) E)
    (ha : ∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val)
    (z v : T) (hv : v ∈ orbit H z) : signedOrbitDimension i z = signedOrbitDimension i v := by
  obtain ⟨j,rfl⟩ := mem_orbit_iff.mp hv
  let C := (LinearMap.mulLeft F (ι j).val).comp (LinearMap.mulRight F ((ι j)⁻¹).val)
  have hinj : Function.Injective C := fun _ _ h =>
    ((ι j)⁻¹).mul_left_inj.mp ((ι j).mul_right_inj.mp h)
  let d := fun x => (LinearMap.mulLeft F (i x) - LinearMap.mulRight F (i x)).comp i
  have hc (w : T) : C (d z w) = d (j • z) (j • w) := by
    change (ι j).val * ((i z * i w - i w * i z) * ((ι j)⁻¹).val) =
      i (j • z) * i (j • w) - i (j • w) * i (j • z)
    simp only [ha, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]
  have he : (LinearMap.range (d z)).map C = LinearMap.range (d (j • z)) := by
    ext u
    constructor
    · rintro ⟨_,⟨w,rfl⟩,rfl⟩
      exact ⟨j • w,(hc w).symm⟩
    · rintro ⟨w,rfl⟩
      exact ⟨_,⟨j⁻¹ • w,rfl⟩,by rw [hc, smul_inv_smul]⟩
  change Module.finrank F (LinearMap.range (d z)) = Module.finrank F (LinearMap.range (d (j • z)))
  rw [← he]
  exact (Submodule.equivMapOfInjective C hinj _).finrank_eq

set_option maxHeartbeats 1000000 in
/-- The nilpotent terms of a signed character germ are square homogeneous, avoid the
opposite shift outside its own regular term, and stay linearly independent after
the Fourier transform. -/
theorem signedGermOrbits : SignedGermOrbitsStatement.{h,o,k} := by
  intro F _ _ _ _ _ E _ _ _ _ _ T _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ ν _
    σ hσ n ι i z he hfix hi hr ha hz O _ Γ r₀ hΓ
  obtain ⟨x,y,hz₀,hdist,hx,hy⟩ := hΓ
  obtain ⟨hcont,h⟩ := signedOrbitModulus σ hσ (n+1) ι i he hfix hi hr ha
  have hsep := (signedOrbitSection σ hσ n ι i z he hfix hi.continuous hi.injective
    (fun v => (hr _).mp ⟨v,rfl⟩) ha hz).2.2.2
  have hreg (a) := ((h (x a)).2.2 (hx a).1).2 ν _ (hx a).2.2
  have hlow (j) := ((h (y j)).2.2 (hy j).1).2 ν _ (hy j).2.2
  have hdim : signedOrbitDimension i z = Γ.dim := hz₀ ▸ (hx r₀).2.1
  refine ⟨?_,?_,?_,?_,hdim,hz₀ ▸ (hx r₀).2.2,?_⟩
  · intro a
    rw [← (hx a).2.1]
    exact (hreg a).2
  · intro j
    rw [← (hy j).2.1]
    exact (hlow j).2
  · intro a hne
    rw [(hreg a).1]
    exact hsep _ (hx a).1 (fun hmem => hne (hdist a r₀ (hz₀.symm ▸ hmem)))
  · intro j
    rw [(hlow j).1]
    apply hsep _ (hy j).1
    intro hmem
    have heq := rank_on_orbit ι i ha z (y j) hmem
    rw [hdim,(hy j).2.1] at heq
    exact (Γ.smaller j).ne heq.symm
  intro ψ β hs hn dT
  let _ := locallyCompactSpace_of_finiteDimensional F T
  let _ := secondCountableTopology_of_finiteDimensional F T
  let _ := compactOpenExhaustion_of_finiteDimensional F T
  choose m hm μ hμ using fun a => (hx a).2.2.descend.2.2
  have hfin := fun a => (hμ a).1
  exact orbitalSeparation ψ hs hn dT H x μ Γ.regular hdist
    (fun a => (hμ a).2.1) (fun a => (hμ a).2.2)

end Langlands.Endoscopy.Generic
