import Langlands.Endoscopy.Tempered.RowDiscriminantMassStatement
import Langlands.Endoscopy.Tempered.DiscriminantMassProof

/-! # Row masses from a cyclic trace and the quotient discriminant -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Module Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open LinearMap (BilinForm)

namespace RowDiscriminantMass

/-- Nonvanishing on the quotient ensures that the pullback of the
ambient pairing to a frame for the kernel is nondegenerate. -/
theorem pullback_nondegenerate {F Y B : Type*} [Field F] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F Y] [AddCommGroup B] [Module F B]
    {β : BilinForm F Y} {d : Y →ₗ[F] Y} {C : B →ₗ[F] Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (hsk : ∀ z y, β z (d y) = -β (d z) y)
    (hi : Function.Injective C) (hk : C.range = LinearMap.ker d) (hD : detModuloKernel d ≠ 0) :
    (β.comp C C).Nondegenerate := by
  have hl (u : B) (hu : ∀ v, β (C u) (C v) = 0) : u = 0 := by
    have hd : d (C u) = 0 := LinearMap.mem_ker.mp (hk ▸ LinearMap.mem_range_self C u)
    apply hi
    rw [map_zero]
    apply hn.1
    intro z
    unfold detModuloKernel at hD
    obtain ⟨y,hy⟩ := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hD)).surjective
      ((LinearMap.ker d).mkQ z)
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker d) y
    rw [LinearMap.equivOfIsUnitDet_apply] at hy
    have hz : z - d w ∈ C.range := by
      rw [hk]
      exact (Submodule.Quotient.eq _).mp hy.symm
    obtain ⟨v,hv⟩ := hz
    have h := hu v
    rwa [hv, map_sub, hsk, hd, map_zero, LinearMap.zero_apply, neg_zero, sub_zero] at h
  exact ⟨hl, fun u hu => hl u fun v => (hs.eq _ _).trans (hu v)⟩

theorem mem_sup_iff {F Y B : Type*} [Field F] [AddCommGroup Y] [Module F Y]
    [AddCommGroup B] [Module F B] {d : Y →ₗ[F] Y} {C : B →ₗ[F] Y}
    (hk : C.range = LinearMap.ker d) (L : AddSubgroup Y) (y : Y) :
    y ∈ L ⊔ (LinearMap.ker d).toAddSubgroup ↔ ∃ u, y - C u ∈ L := by
  rw [← hk, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨z,hz,_,⟨u,rfl⟩,rfl⟩
    exact ⟨u, by rwa [add_sub_cancel_right]⟩
  · rintro ⟨u,hu⟩
    exact ⟨_,hu,C u,⟨u,rfl⟩,sub_add_cancel _ _⟩

section Trace

variable {F R G Y : Type*} [NontriviallyNormedField F] [CompleteSpace F] [Ring R] [Algebra F R]
  [Group G] [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y] [MulAction G Y]

private theorem mul_conj (ρ : G →* R) (g : G) (y z : R) :
    ρ g * y * ρ g⁻¹ * (ρ g * z * ρ g⁻¹) = ρ g * (y * z) * ρ g⁻¹ := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (ρ g * y) (ρ g⁻¹), ← map_mul, inv_mul_cancel,
    map_one, mul_one, mul_assoc (ρ g) y]

theorem traceFacts (ι : Y →ₗ[F] R) (ρ : G →* R) (t : R →ₗ[F] F)
    (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y) (hi : Function.Injective ι)
    (ht : ∀ z u, t (z * u) = t (u * z)) (hg : ∀ g : G, ∀ y, ι (g • y) = ρ g * ι y * ρ g⁻¹)
    (hd : ∀ y z, ι (d y z) = ι y * ι z - ι z * ι y) (hβ : ∀ y z, β y z = t (ι y * ι z)) :
    β.IsSymm ∧ (∀ g : G, ∀ y z, β (g • y) (g • z) = β y z) ∧
    (∀ y z u, β z (d y u) = -β (d y z) u) ∧ (∀ z, Continuous (fun y => d y z)) ∧
    (∀ (a : Fˣ) (g : G) y z, d (a • (g • y)) (g • z) = (a : F) • (g • d y z)) ∧
    ∀ y z, Commute (ι z) (ι y) ↔ z ∈ LinearMap.ker (d y) := by
  refine ⟨⟨fun y z => by rw [hβ, hβ, ht]⟩,?_,?_,?_,?_,?_⟩
  · intro g y z
    rw [hβ, hβ, hg, hg, mul_conj, ht, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · intro y z u
    rw [hβ, hβ, hd, hd, mul_sub, sub_mul, map_sub, map_sub, neg_sub, ← mul_assoc,
      ht (ι z) (ι u * ι y), mul_assoc (ι u), ht (ι u)]
  · intro z
    have h (y : Y) : d y z = -d z y := by
      apply hi
      rw [map_neg, hd, hd, neg_sub]
    simp_rw [h]
    exact (d z).continuous_of_finiteDimensional.neg
  · intro a g y z
    apply hi
    change ι (d ((a : F) • (g • y)) (g • z)) = _
    rw [hd, map_smul ι (a : F), map_smul ι (a : F), hg, hg, hg, hd, smul_mul_assoc,
      mul_smul_comm, ← smul_sub, mul_conj, mul_conj, mul_sub, sub_mul]
  · intro y z
    rw [LinearMap.mem_ker, ← hi.eq_iff, hd, map_zero, sub_eq_zero]
    exact eq_comm

end Trace
end RowDiscriminantMass

theorem rowDiscriminantMass : RowDiscriminantMassStatement := by
  intro F _ _ _ _ G _ _ _ _ _ μ Y _ _ _ _ _ _ B _ _ _ _ _ I _ _ R _ _ ι ρ t ψ β d C b k db _
    dy e s O A N L v δ Δ X x γ w q hi ht hg hd hβ hn hdy hc hp hX hr hD hm hx hL hmatch hw hδ
  obtain ⟨hs,ha,hsk,hdc,hcov,hker⟩ := RowDiscriminantMass.traceFacts ι ρ t β d hi ht hg hd hβ
  have hk (y : Y) (hy : ∀ z, Commute (ι z) (ι y) ↔ z ∈ (C y).range) :
      (C y).range = LinearMap.ker (d y) := by
    ext z
    exact (hy z).symm.trans (hker y z)
  have hγ (j : Fin A.count) : (γ j).Nondegenerate :=
    RowDiscriminantMass.pullback_nondegenerate (C := (C (X j)).toLinearMap) hs hn (hsk (X j))
      (hX j).1 (hk _ (hX j).2) (hD j)
  have hterm := fun j => discriminantMass ψ β d C b k db (A.term j) e s (v j) hs hn ha hsk hdc hc
    (fun p z => hcov ((s ^ 2) ^ p.1) p.2⁻¹ (X j) z) (hp j) (hr j) (hD j) (hγ j) (hm j)
  choose a ha using hterm
  refine ⟨a, fun j => (ha j).1, ?_⟩
  intro r j hinc
  have hnear : ∀ᶠ y in 𝓝 (x r), (C y).range = LinearMap.ker (d y) :=
    (hx r).2.mono hk
  have hlat (y : Y) : (∀ z ∈ L r, ψ.complex (β z (d (x r) y)) = 1) ↔
      ∃ u, y - C (x r) u ∈ L r :=
    (hmatch r y).trans (RowDiscriminantMass.mem_sup_iff (C := (C (x r)).toLinearMap)
      hnear.self_of_nhds (L r) y)
  have heq := ((ha j).2 (x r) (L r) hinc (hx r).1 hnear (hL r).1 (hL r).2 hlat).2
  rw [hw, hδ r j hinc]
  unfold q
  rw [hdy]
  exact congrArg (Δ r * ·) heq.symm

end Langlands.Endoscopy.Tempered
