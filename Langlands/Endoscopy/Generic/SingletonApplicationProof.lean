import Langlands.Endoscopy.Generic.SingletonApplication
import Langlands.Endoscopy.Generic.SingletonProof
import Langlands.Endoscopy.Tempered.RegularCoefficientProof
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Applying the principal comparison to the restricted packet -/

namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis MeasureTheory ECR Whittaker Tempered
open scoped Classical

universe u v w i g r o t a h x y k j b m l e z s ee kk

/-- If every full character occurs, its restriction must agree with the
restriction of the trivial character on a singleton. -/
private theorem singletonRestriction {B : Type b} [AddCommGroup B]
    {A : Type i} [AddCommGroup A] [Finite A] {I : Type m} [Fintype I] {J : Type o}
    (q : B →+ A) (η : I → AddChar B ℂ) (θ : J → AddChar A ℂ) (res : J → I)
    (hi : Function.Injective q) (hc : Fintype.card I = 1)
    (hr : ∀ i b, θ i (q b) = η (res i) b) (hs : Function.Surjective θ) :
    Function.Surjective η := by
  obtain ⟨i, hall⟩ := Fintype.card_eq_one_iff.mp hc
  obtain ⟨j, hj⟩ := hs 1
  have hzero (b : B) : b = 0 := by
    apply hi
    rw [map_zero]
    apply AddChar.forall_apply_eq_zero.mp
    intro ψ
    obtain ⟨k, rfl⟩ := hs ψ
    rw [hr, hall (res k), ← hall (res j), ← hr, hj, AddChar.one_apply]
  intro ψ
  refine ⟨i, ?_⟩
  ext b
  rw [hzero b, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]

/-- The unweighted connected value is the sum of the restricted characters.
This uses only the identity sign of the tempered packet. -/
private theorem connectedSum {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    {I : Type m} [Fintype I] (res : packet.Occ → I) (hP : P.sArthur = 0)
    (f : S.ConnectedTest P.group) (θ : I → ℂ) (hr : RestrictsAt packet res f θ) :
    S.connectedValue P packet f = ∑ i, θ i := by
  have hn : ((C.kind P.group).index : ℂ) ≠ 0 := by
    cases C.kind P.group <;> norm_num [Kind.index]
  simp only [Spectrum.connectedValue, Spectrum.distribution, hP, add_zero, map_zero,
    AddChar.map_zero_eq_one, one_mul]
  rw [← Fintype.sum_fiberwise res (fun i => S.theta P.group (packet.label i) f.val)]
  unfold RestrictsAt at hr
  simp_rw [hr]
  rw [← Finset.mul_sum, inv_mul_cancel_left₀ hn]

/-- The strong generic packet conclusion at the fixed datum. -/
theorem smoothConjecture_of_principal :
    SingletonApplicationStatement.{u,v,w,i,g,r,o,t,a,h,x,y,k,j,b,m,l,e,z,s,ee,kk} := by
  intro F _ _ _ _ _ H _ _ _ _ _ _ _ _ μ _ w₀ φ S _ _ Cφ Q C S₀ P packet L
    B _ q e₀ η res p hp E
  let := E.canonicalNormedField
  let := E.canonicalValuativeRel
  let : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
  intro _ σ hσ ψ hψ n G ν hν ρ hadm hirr ht W R X Y _ _ O _ J _ A A' c d z a r₀ j₀
    D T A₀ hc hs hη hq hP hres hrest hecr htw hD hexp hA hA₀ hadj htrans hnorm hmw
  let Q₀ : Packet.PairedPacket.{m,b,m} Q.I B := ⟨Q.I, id, η⟩
  have hsurj : Function.Surjective η := hs.elim id
    (singletonRestriction q η packet.pairing res hq.1 hc hres)
  have hR : R.Realizes packet D (∑ i, T i) := by
    refine ⟨htw, fun f h hfh => ?_⟩
    rw [LinearMap.sum_apply]
    exact connectedSum packet res hP (R.connected h) _ (hrest f h hfh)
  have hlim (i : Q.I) : A₀.HasLimit (T i) (A'.coeff i) := by
    intro y
    obtain ⟨j, hall⟩ := Fintype.card_eq_one_iff.mp hc
    let : Unique Q.I := ⟨⟨i⟩, fun k => (hall k).trans (hall i).symm⟩
    simpa only [T, A₀, LinearMap.comp_apply, CharacterFamily.weighted, Fintype.sum_unique,
      one_smul, one_mul] using!
      regularLimit μ ⟨Q.V, Q.π, Q.adm, Q.irr⟩ (fun _ => 1) A' hexp y
  obtain ⟨i, hi, hu, htriv⟩ := singleton.{u,v,w,i,g,r,o,t,a,h,x,y,k,j,b,m,m,l,e,0,z}
    packet L Q₀ μ w₀.U w₀.χ Q.π Q.adm Q.irr p E (F := F) σ hσ ψ hψ n ν ρ hadm hirr ht
    W R A A₀ c A'.coeff d z a r₀ j₀ hc hsurj hecr hR hD hlim hA hA₀ hadj htrans hnorm hmw
  refine ⟨i, hi, hu, fun x => ?_⟩
  obtain ⟨b, rfl⟩ := e₀.surjective x
  exact (hη i b.toAdd).trans (htriv b.toAdd)

end Langlands.Endoscopy.Generic
