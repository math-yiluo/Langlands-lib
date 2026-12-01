import Langlands.ClassFieldTheory.Global.CohomologyMaps
import Langlands.GroupTheory.TransferDoubleCoset

/-! # The relative Weil transfer under an isomorphism of intermediate fields

Let `σ` be an automorphism of a number field `L` and `f : M ≃+* D` an isomorphism of
subfields of `L` (given as number fields with algebra maps to `L`) with
`σ ∘ (M → L) = (D → L) ∘ f`. The idele-class inclusions `C_M → C_L` and `C_D → C_L`
intertwine the transports along `f` and `σ`. If a bijective homomorphism
`W_{L/M} → W_{L/D}` acts on `C_L` through `σ`, then it intertwines the transfers
`W_{L/M} → C_M` and `W_{L/D} → C_D` with the transport along `f`.
-/

noncomputable section

namespace Langlands.ClassFieldTheory.Global

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

universe u

section Inclusion

variable {M D L : Type u} [Field M] [NumberField M] [Field D] [NumberField D] [Field L]
  [NumberField L] [Algebra M L] [Algebra D L]

omit [NumberField M] [NumberField D] [NumberField L] in
/-- Compatible isomorphisms `M ≃ D` and `L ≃ L` correspond on the places below. -/
theorem finitePlaceEquiv_under_of_comm (e : M ≃+* D) (f : L ≃+* L)
    (h : ∀ a : M, f (algebraMap M L a) = algebraMap D L (e a)) (q : HeightOneSpectrum (𝓞 L)) :
    finitePlaceEquiv e (q.under (𝓞 D)) = (finitePlaceEquiv f q).under (𝓞 M) := by
  have key : ∀ x : 𝓞 M, algebraMap (𝓞 D) (𝓞 L) (RingOfIntegers.mapRingEquiv e x) =
      RingOfIntegers.mapRingEquiv f (algebraMap (𝓞 M) (𝓞 L) x) := fun x =>
    RingOfIntegers.ext (h x).symm
  apply HeightOneSpectrum.ext
  ext x
  change algebraMap (𝓞 D) (𝓞 L) (RingOfIntegers.mapRingEquiv e x) ∈ q.asIdeal ↔
    RingOfIntegers.mapRingEquiv f (algebraMap (𝓞 M) (𝓞 L) x) ∈ q.asIdeal
  rw [key]

/-- The finite-adele inclusions intertwine the transports along compatible isomorphisms
`M ≃ D` and `L ≃ L`. -/
theorem finiteAdeleInclusion_finiteAdeleEquiv_of_comm (e : M ≃+* D) (f : L ≃+* L)
    (h : ∀ a : M, f (algebraMap M L a) = algebraMap D L (e a))
    (x : FiniteAdeleRing (𝓞 M) M) :
    finiteAdeleInclusion (finiteAdeleEquiv e x) =
      finiteAdeleEquiv f (finiteAdeleInclusion x) := by
  apply FiniteAdeleRing.ext
  intro q
  change FiniteExtension.completionMap (q.under (𝓞 D)) q
      (finiteCompletionEquiv e (q.under (𝓞 D)) (x (finitePlaceEquiv e (q.under (𝓞 D))))) =
    finiteCompletionEquiv f q (FiniteExtension.completionMap
      ((finitePlaceEquiv f q).under (𝓞 M)) (finitePlaceEquiv f q)
      (x ((finitePlaceEquiv f q).under (𝓞 M))))
  exact adicCompletion_coordinate_eq (finitePlaceEquiv_under_of_comm e f h q)
    (fun y => FiniteExtension.completionMap (q.under (𝓞 D)) q
      (finiteCompletionEquiv e (q.under (𝓞 D)) y))
    (fun y => finiteCompletionEquiv f q (FiniteExtension.completionMap
      ((finitePlaceEquiv f q).under (𝓞 M)) (finitePlaceEquiv f q) y))
    ((FiniteExtension.continuous_completionMap (q.under (𝓞 D)) q).comp
      (continuous_finiteCompletionEquiv e (q.under (𝓞 D))))
    ((continuous_finiteCompletionEquiv f q).comp
      (FiniteExtension.continuous_completionMap ((finitePlaceEquiv f q).under (𝓞 M))
        (finitePlaceEquiv f q)))
    (fun a => by simp only [finiteCompletionEquiv_coe, FiniteExtension.completionMap_coe, h])
    (fun Q => x Q)

/-- The infinite-adele maps intertwine the transports along compatible isomorphisms
`M ≃ D` and `L ≃ L`. -/
theorem infiniteAdeleMap_infiniteAdeleEquiv_of_comm (e : M ≃+* D) (f : L ≃+* L)
    (h : ∀ a : M, f (algebraMap M L a) = algebraMap D L (e a)) (x : InfiniteAdeleRing M) :
    infiniteAdeleMap (algebraMap D L) (infiniteAdeleEquiv e x) =
      infiniteAdeleEquiv f (infiniteAdeleMap (algebraMap M L) x) := by
  have hc : (algebraMap D L).comp e.toRingHom = f.toRingHom.comp (algebraMap M L) := by
    ext a
    exact (h a).symm
  change infiniteAdeleMap (algebraMap D L) (infiniteAdeleMap e.toRingHom x) =
    infiniteAdeleMap f.toRingHom (infiniteAdeleMap (algebraMap M L) x)
  rw [← RingHom.comp_apply, ← infiniteAdeleMap_comp, hc, infiniteAdeleMap_comp,
    RingHom.comp_apply]

/-- The adele inclusions intertwine the transports along compatible isomorphisms
`M ≃ D` and `L ≃ L`. -/
theorem adeleInclusion_adeleEquiv_of_comm (e : M ≃+* D) (f : L ≃+* L)
    (h : ∀ a : M, f (algebraMap M L a) = algebraMap D L (e a)) (x : AdeleRing (𝓞 M) M) :
    adeleInclusion (adeleEquiv e x) = adeleEquiv f (adeleInclusion x) :=
  Prod.ext (infiniteAdeleMap_infiniteAdeleEquiv_of_comm e f h x.1)
    (finiteAdeleInclusion_finiteAdeleEquiv_of_comm e f h x.2)

/-- The idele-class inclusions `C_M → C_L` and `C_D → C_L` intertwine the transports along
compatible isomorphisms `M ≃ D` and `L ≃ L`. -/
theorem ideleClassInclusion_ideleClassEquiv_of_comm (e : M ≃+* D) (f : L ≃+* L)
    (h : ∀ a : M, f (algebraMap M L a) = algebraMap D L (e a))
    (x : IdeleClassGroup (𝓞 M) M) :
    ideleClassInclusion (K := D) (L := L) (ideleClassEquiv e x) =
      ideleClassEquiv f (ideleClassInclusion (K := M) (L := L) x) := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    change (QuotientGroup.mk (ideleInclusion (ideleEquiv e a)) : IdeleClassGroup (𝓞 L) L) =
      QuotientGroup.mk (ideleEquiv f (ideleInclusion a))
    exact congrArg QuotientGroup.mk (Units.ext (adeleInclusion_adeleEquiv_of_comm e f h a))

end Inclusion

namespace RelativeWeilGroup

variable (c : FundamentalClass.ClassFamily.{u}) {M D L : Type u} [Field M] [NumberField M]
  [Field D] [NumberField D] [Field L] [NumberField L] [Algebra M L] [Algebra D L]
  [IsGalois M L] [IsGalois D L]

attribute [local instance] relativeIdeleClassAction relativeGaloisTopology

/-- A bijective homomorphism `W_{L/M} → W_{L/D}` which acts on `C_L` through an automorphism
`σ` of `L` intertwines the transfers to `C_L` with `σ`. This is the double-coset formula for
the transfer with a single double coset. -/
theorem ideleTransfer_map_of_bijective
    (ψ : RelativeWeilGroup c M L →* RelativeWeilGroup c D L) (hψ : Function.Bijective ψ)
    (σ : L ≃+* L)
    (hincl : ∀ b, ψ (inclusion c M L b) = inclusion c D L (ideleClassEquiv σ b))
    (y : RelativeWeilGroup c M L) :
    ideleTransfer c D L (ψ y) = ideleClassEquiv σ (ideleTransfer c M L y) := by
  classical
  let HD := ideleClassSubgroup c D L
  let HM := ideleClassSubgroup c M L
  let ϕD := (ideleClassSubgroupEquiv c D L).toMulEquiv.toMonoidHom
  let ϕM := (ideleClassSubgroupEquiv c M L).toMulEquiv.toMonoidHom
  let σC : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 L) L :=
    (ideleClassEquiv σ).toMulEquiv.toMonoidHom
  have hK : ∀ (_ : Unit) (l : RelativeWeilGroup c M L),
      l ∈ HM ↔ (1 : RelativeWeilGroup c D L)⁻¹ * ψ l * 1 ∈ HD := by
    intro _ l
    rw [inv_one, one_mul, mul_one]
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨ideleClassEquiv σ b, (hincl b).symm⟩
    · rintro ⟨b, hb⟩
      refine ⟨(ideleClassEquiv σ).symm b, hψ.1 ?_⟩
      rw [hincl, ContinuousMulEquiv.apply_symm_apply, hb]
  have hϕ : ∀ (i : Unit) (k : HM), (σC.comp ϕM) k =
      ϕD ⟨(1 : RelativeWeilGroup c D L)⁻¹ * ψ k * 1, (hK i k).1 k.2⟩ := by
    rintro _ ⟨_, b, rfl⟩
    have hk : (⟨(1 : RelativeWeilGroup c D L)⁻¹ * ψ (inclusion c M L b) * 1,
        (hK () _).1 ⟨b, rfl⟩⟩ : HD) =
        ⟨inclusion c D L (ideleClassEquiv σ b), _, rfl⟩ :=
      Subtype.ext (by simp only [inv_one, one_mul, mul_one, hincl])
    rw [hk]
    change ideleClassEquiv σ (ideleClassSubgroupEquiv c M L ⟨inclusion c M L b, b, rfl⟩) =
      ideleClassSubgroupEquiv c D L ⟨inclusion c D L (ideleClassEquiv σ b), _, rfl⟩
    rw [ideleClassSubgroupEquiv_inclusion, ideleClassSubgroupEquiv_inclusion]
  have h := Langlands.GroupTheory.Transfer.transfer_comp_eq_prod_of_conj (H := HD)
    (A := IdeleClassGroup (𝓞 L) L) (ψ := ψ) (t := fun _ : Unit => (1 : RelativeWeilGroup c D L))
    (K := fun _ => HM) (hK := hK) ϕD (fun _ => σC.comp ϕM) hϕ
    (fun g => by
      obtain ⟨l, rfl⟩ := hψ.2 g
      exact ⟨(), l, 1, HD.one_mem, by rw [mul_one, mul_one]⟩)
    (fun _ _ _ _ _ _ => rfl) y
  rw [Fintype.prod_unique] at h
  have h2 := Langlands.GroupTheory.Transfer.transfer_comp (H := HM)
    (A := IdeleClassGroup (𝓞 L) L) (B := IdeleClassGroup (𝓞 L) L) ϕM σC y
  rw [ideleTransfer_apply, ideleTransfer_apply]
  exact h.trans h2

/-- Under the hypotheses of `ideleTransfer_map_of_bijective`, if moreover `σ` carries `M`
to `D` through `f : M ≃+* D`, then the homomorphism intertwines the transfers
`W_{L/M} → C_M` and `W_{L/D} → C_D` with the transport along `f`. -/
theorem transfer_map_of_bijective
    (ψ : RelativeWeilGroup c M L →* RelativeWeilGroup c D L) (hψ : Function.Bijective ψ)
    (σ : L ≃+* L) (f : M ≃+* D) (hf : ∀ a : M, σ (algebraMap M L a) = algebraMap D L (f a))
    (hincl : ∀ b, ψ (inclusion c M L b) = inclusion c D L (ideleClassEquiv σ b))
    (y : RelativeWeilGroup c M L) :
    transfer c D L (ψ y) = ideleClassEquiv f (transfer c M L y) := by
  symm
  apply eq_transfer_of_ideleClassInclusion_eq
  rw [ideleClassInclusion_ideleClassEquiv_of_comm f σ hf, ideleClassInclusion_transfer,
    ideleTransfer_map_of_bijective c ψ hψ σ hincl]

end RelativeWeilGroup

end Langlands.ClassFieldTheory.Global
