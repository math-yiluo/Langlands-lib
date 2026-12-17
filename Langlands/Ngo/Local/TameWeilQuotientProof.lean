import Langlands.Ngo.Local.TameWeilQuotient
import Langlands.Ngo.Local.FixedWeilDescentProof
import Langlands.Ngo.Local.TameBranchReductionProof
import Langlands.Ngo.Local.TameCanonicalProof

/-! # Computing the tame quotient by descent and specialization -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open GroupScheme CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v w t z

/-- The generic fixed Weil group is unchanged by normalization. -/
theorem weilPull_bijective {R F C X : Type u} [CommRing R] [Field F] [Algebra R F] [CommRing C]
    [Algebra R C] [Module.Finite R C] [AddCommGroup X] {W : Type w} [Group W]
    (ρ : W →* (C →ₐ[R] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (h : Function.Injective (generic R F C)) :
    Function.Bijective (FixedWeil.coverMapHom ρ (action F ρ) τ (pullback R F C)
      (action_pullback F ρ) (CommAlgCat.of (CommRingCat.of R) F)) := by
  apply FixedWeil.coverMapHom_bijective
  refine FixedWeil.coverTensor_bijective (pullback R F C) F ?_ F
  have hl : Function.LeftInverse (generic R F C)
      (Algebra.TensorProduct.lTensor (S := F) F (pullback R F C)) :=
    fun a => DFunLike.congr_fun (generic_pullback R F C) a
  exact ⟨hl.injective, fun a => ⟨generic R F C a, h (hl _)⟩⟩

private theorem pull_eq_restrict {A B D E : Type*} [Group A] [Group B] [Group D] [Group E]
    (f : A →* D) (g : B →* D) (l : A →* E) (r : B →* E) (v : E →* D)
    (hf : Function.Injective f) (hl : Function.Surjective l)
    (hp : ∀ p, v (l p) = f p) (hq : ∀ q, v (r q) = g q) (q : B) (p : A) :
    r q = l p ↔ g q = f p := by
  obtain ⟨p', h⟩ := hl (r q)
  rw [← h, ← hq, ← h, hp]
  exact ⟨fun e => by rw [← hp, ← hp p, e], fun e => congrArg l (hf e)⟩

private theorem integral_characters_ext {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (PowerSeries K) L] {X : Type u} [AddCommGroup X]
    {p q : Multiplicative X →* (integralClosure (PowerSeries K) L)ˣ}
    (h : (integralUnit K L).comp p = (integralUnit K L).comp q) : p = q := by
  apply MonoidHom.ext
  intro m
  exact integralUnit_injective K L (DFunLike.congr_fun h m)

private theorem quotient_ext {I : Type t} [Group I] {Y : Type z} [AddCommGroup Y]
    (β : Representation ℤ I Y) {a b : Multiplicative β.Coinvariants}
    (h : ∀ y, a = ofAdd (Coinvariants.mk β y) ↔ b = ofAdd (Coinvariants.mk β y)) :
    a = b := by
  obtain ⟨y, hy⟩ := Coinvariants.mk_surjective β b.toAdd
  have hb : b = ofAdd (Coinvariants.mk β y) := congrArg ofAdd hy.symm
  exact ((h y).mpr hb).trans hb.symm

set_option maxHeartbeats 2400000 in
theorem tameWeilQuotient : TameWeilQuotientStatement.{u,v,w,t,z} := by
  intro K L _ _ _ _ _ _ _ C X _ _ _ _ _ _ Y _ W _ _ I _ ρ τ x θ π α β e hα he hd hx hθ hπ hn hc
  let _ := (PowerSeries.constantCoeff : PowerSeries K →+* K).toAlgebra
  intro r s hr h σ pull res red ev
  have hfac (i j : I) (hij : θ i = θ j) : α i = α j := by
    have h' : π i = π j := by
      apply hx
      apply AlgHom.ext
      intro a
      exact (hπ i a).symm.trans ((congrArg (fun g => g (x a)) hij).trans (hπ j a))
    apply LinearMap.ext
    intro m
    rw [hα, hα, h']
  obtain ⟨f, ⟨hf, hformula⟩, _⟩ := tameCanonical θ α β e hfac he hc
  obtain ⟨c, ζ, g, hζ, hg⟩ := hc
  obtain ⟨hi, hgen, _, hint, hpull, hres⟩ := fixedWeilDescent ρ τ x θ π hd hx hθ hπ
  have him (p : Multiplicative X →* Lˣ) :
      p ∈ (weilGenericEval ρ τ x).range ↔ p ∈ inertiaTorus θ α := by
    rw [hgen, inertiaTorus, Subgroup.mem_iInf]
    exact ⟨fun h i m => by rw [hα]; exact h i m,
      fun h i m => by rw [← hα]; exact h i m⟩
  let j := (weilGenericEval ρ τ x).codRestrict (inertiaTorus θ α)
    (fun p => (him _).mp ⟨p, rfl⟩)
  have hj : Function.Surjective j := by
    intro p
    obtain ⟨a, ha⟩ := (him _).mpr p.property
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨f.comp j, ⟨hf.comp hj, fun d η i hη hi p y =>
    (hformula d η i hη hi).1 (j p) y, ?_⟩, ?_⟩
  · intro p
    refine ((hformula c ζ g hζ hg).2 (j p)).trans ?_
    have hres' := pull_eq_restrict (weilGenericEval ρ τ x) (weilNormalizedEval ρ τ x)
      pull res (weilGenericEval σ τ (x.comp (generic (PowerSeries K) (LaurentSeries K) C)))
      hi (weilPull_bijective ρ τ hn).2 hpull hres
    have hu (q) : (integralUnit K L).comp (branchUnits σ τ r q) = weilNormalizedEval ρ τ x q := by
      apply MonoidHom.ext
      intro m
      apply Units.ext
      exact hr (Algebra.TensorProduct.rid (PowerSeries K) (PowerSeries K)
        (algebra (PowerSeries K) (LaurentSeries K) C) (q.val m))
    have hred := (tameBranchReduction c s).2 σ τ π.range r h
    constructor
    · rintro ⟨a, b, ha, hb, hneutral⟩
      have hm := (hgen _).mp ((him _).mpr (j p).property)
      obtain ⟨q, hq⟩ := (hint (j p).val).mpr ⟨hm, fun m => by
        rw [← ha]
        exact (a m).val.property⟩
      refine ⟨q, (hres' q p).mpr hq, ?_⟩
      have hqa : branchUnits σ τ r q = a := integral_characters_ext ((hu q).trans (hq.trans ha.symm))
      have hb' : inertiaFixedPoint τ π α hα (ev (red q)) = b := by
        apply Subtype.ext
        exact (hred q).1.trans ((congrArg (tameResidue c).comp hqa).trans hb.symm)
      exact hb'.symm ▸ hneutral
    · rintro ⟨q, hq, hneutral⟩
      exact ⟨branchUnits σ τ r q, inertiaFixedPoint τ π α hα (ev (red q)),
        (hu q).trans ((hres' q p).mp hq), (hred q).1, hneutral⟩
  · intro f' hf'
    apply MonoidHom.ext
    intro p
    exact quotient_ext β fun y => (hf'.2.1 c ζ g hζ hg p y).trans
      ((hformula c ζ g hζ hg).1 (j p) y).symm

end Langlands.Ngo.Local
