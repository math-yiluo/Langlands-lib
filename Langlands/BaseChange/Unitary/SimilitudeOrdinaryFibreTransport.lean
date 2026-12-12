import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitPatches
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-!
# Transport of ordinary regular similitude classes

Commuting regular parameters have the same ambient centralizer. A fixed
similitude frame transports each ordinary conjugacy class across the parameters.
-/

open Langlands.Shimura.KottwitzLocal Langlands.TraceFormula Set

namespace Langlands.BaseChange.Unitary.SimilitudeModel

noncomputable section

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

theorem commute_matrixUnit_iff_of_commute_regular {γ η : C.G}
    (hγ : C.IsRegularSemisimple γ) (hη : C.IsRegularSemisimple η) (h : Commute γ η)
    (x : C.H) : Commute x (C.matrixUnit γ) ↔ Commute x (C.matrixUnit η) := by
  obtain ⟨v, hv⟩ := C.exists_mem_cyclicVectorLocus hγ
  obtain ⟨u, hu⟩ := C.exists_mem_cyclicVectorLocus hη
  exact C.commute_matrixUnit_iff_of_mem_cyclicVectorLocus hv hu h x

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem centralizer_eq_of_commute_regular {γ η : C.G}
    (hγ : C.IsRegularSemisimple γ) (hη : C.IsRegularSemisimple η) (h : Commute γ η) :
    C.centralizer γ = C.centralizer η := by
  ext x
  rw [C.mem_centralizer_iff, C.mem_centralizer_iff]
  exact C.commute_matrixUnit_iff_of_commute_regular hγ hη h _

/-- Conjugate a parameter in a regular centralizer by an ambient stable frame. -/
def stableConjugateInCentralizer {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (x : {x : C.G | C.IsStablyConjugate γ x})
    (a : {a : C.H // MulAut.conj a (C.matrixUnit γ) = C.matrixUnit x.val})
    (η : C.centralizer γ) : {y : C.G | C.IsStablyConjugate η.val y} :=
  ⟨(C.centralizerConj hγ a.val a.property x.property.1 η).val, rfl, a.val,
    (C.centralizerConj_matrixUnit hγ a.val a.property x.property.1 η).symm⟩

@[simp] theorem stableConjugateInCentralizer_matrixUnit {γ : C.G}
    (hγ : C.IsRegularSemisimple γ) (x : {x : C.G | C.IsStablyConjugate γ x})
    (a : {a : C.H // MulAut.conj a (C.matrixUnit γ) = C.matrixUnit x.val}) (η : C.centralizer γ) :
    C.matrixUnit (C.stableConjugateInCentralizer hγ x a η).val = MulAut.conj a.val (C.matrixUnit η.val) :=
  rfl

private theorem conjugator_iff_commute {H : Type*} [Group H] (k a b t : H) :
    k⁻¹ * (a * t * a⁻¹) * k = b * t * b⁻¹ ↔ Commute (b⁻¹ * k⁻¹ * a) t := by
  constructor
  · intro h
    change (b⁻¹ * k⁻¹ * a) * t = t * (b⁻¹ * k⁻¹ * a)
    calc
      _ = b⁻¹ * (k⁻¹ * (a * t * a⁻¹) * k) * (k⁻¹ * a) := by group
      _ = _ := by rw [h]; group
  · intro h
    calc
      _ = b * ((b⁻¹ * k⁻¹ * a) * t) * (a⁻¹ * k) := by group
      _ = _ := by rw [h.eq]; group

/-- An ordinary conjugator works for two regular parameters in the same
centralizer when the ambient frames on both sides are held fixed. -/
theorem isConjugate_iff_of_same_frames {γ η x x' y y' : C.G}
    (hγ : C.IsRegularSemisimple γ) (hη : C.IsRegularSemisimple η) (h : Commute γ η)
    (a b : C.H)
    (hx : MulAut.conj a (C.matrixUnit γ) = C.matrixUnit x)
    (hx' : MulAut.conj b (C.matrixUnit γ) = C.matrixUnit x')
    (hy : MulAut.conj a (C.matrixUnit η) = C.matrixUnit y)
    (hy' : MulAut.conj b (C.matrixUnit η) = C.matrixUnit y') :
    IsTwistedConjugate ⊤ (MonoidHom.id C.G) x x' ↔
      IsTwistedConjugate ⊤ (MonoidHom.id C.G) y y' := by
  have hconj (k : C.G) : k⁻¹ * x * k = x' ↔ k⁻¹ * y * k = y' := by
    rw [← C.matrixUnit_injective.eq_iff, ← C.matrixUnit_injective.eq_iff (a := k⁻¹ * y * k)]
    simp only [map_mul, map_inv, ← hx, ← hx', ← hy, ← hy', MulAut.conj_apply]
    rw [conjugator_iff_commute, conjugator_iff_commute]
    exact C.commute_matrixUnit_iff_of_commute_regular hγ hη h _
  constructor <;> rintro ⟨k, hk, h'⟩
  · exact ⟨k, hk, (hconj k).mp h'⟩
  · exact ⟨k, hk, (hconj k).mpr h'⟩

/-- Transport a complete ordinary fibre by retaining the frames and using the
same indexing set. -/
def transportOrdinaryRepresentatives {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (η : C.centralizer γ) (hη : C.IsRegularSemisimple η.val)
    (r : ConjugacyRepresentatives (MonoidHom.id C.G) {x | C.IsStablyConjugate γ x})
    (a : ∀ i, {a : C.H // MulAut.conj a (C.matrixUnit γ) = C.matrixUnit (r.rep i).val}) :
    ConjugacyRepresentatives (MonoidHom.id C.G) {y | C.IsStablyConjugate η.val y} where
  count := r.count
  rep i := C.stableConjugateInCentralizer hγ (r.rep i) (a i) η
  covers z := by
    let b : {b : C.H // MulAut.conj b (C.matrixUnit η.val) = C.matrixUnit z.val} :=
      ⟨z.property.2.choose, z.property.2.choose_spec⟩
    have hηcomm : Commute η.val γ := Subgroup.mem_centralizer_singleton_iff.mp η.property
    let γ' : C.centralizer η.val := ⟨γ, Subgroup.mem_centralizer_singleton_iff.mpr hηcomm.symm⟩
    let x := C.stableConjugateInCentralizer hη z b γ'
    obtain ⟨i, hi⟩ := r.covers x
    exact ⟨i, (C.isConjugate_iff_of_same_frames hγ hη hηcomm.symm (a i).val b.val
      (a i).property (C.stableConjugateInCentralizer_matrixUnit hη z b γ').symm
      (C.stableConjugateInCentralizer_matrixUnit hγ (r.rep i) (a i) η).symm b.property).mp hi⟩
  distinct i j hij := by
    have hηcomm : Commute η.val γ := Subgroup.mem_centralizer_singleton_iff.mp η.property
    exact r.distinct i j ((C.isConjugate_iff_of_same_frames hγ hη hηcomm.symm (a i).val (a j).val
      (a i).property (a j).property (C.stableConjugateInCentralizer_matrixUnit hγ (r.rep i) (a i) η).symm
      (C.stableConjugateInCentralizer_matrixUnit hγ (r.rep j) (a j) η).symm).mpr hij)

end

end Langlands.BaseChange.Unitary.SimilitudeModel
