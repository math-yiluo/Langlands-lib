import Langlands.Stabilization.Local.PadicSplitting
import Langlands.Stabilization.Local.PadicNormProof
import Langlands.Weil.Local.FiniteGaloisEquivariance
import Langlands.Weil.Local.ExtensionNormReciprocity

noncomputable section

namespace Langlands.Stabilization.Local.PadicSplitting

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted TwistedTerms
open Weil.Local LocalFactor.RankOne LocalClassField WeilLocalization
open GroupExtensionPushout

universe u v w

private theorem descend {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
    (e : ReciprocityCandidate K) {A : Type w} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (ζ : localWeilGroup K →ₜ* A) :
    letI := K.canonicalTopologicalData.topology
    ∃ χ : K.Carrierˣ →ₜ* A, ∀ y, χ (reciprocityUnits K e y)⁻¹ = ζ y := by
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  refine ⟨((abelianizationLift ζ).comp e.symm).comp (ContinuousMonoidHom.inv _), ?_⟩
  intro y
  change abelianizationLift ζ (e.symm (e (WeilQuotients.projection (localResidueDegree K) y))⁻¹⁻¹) = _
  rw [inv_inv, ContinuousMulEquiv.symm_apply_apply]
  rfl

private theorem conjugacy {Γ W A B : Type*} [Group Γ] [Group W] [TopologicalSpace W]
    [CommGroup A] [TopologicalSpace A] [CommGroup B] {P : Terms Γ A B} {q : W →* Γ}
    (x : H10 P q) (g : W) (k : q.ker) :
    character x (conjugateKernel q g k) = P.first (q g) (character x k) ∧
      P.d (character x k) = 1 := by
  induction x using Quotient.inductionOn with
  | _ x =>
    constructor
    · have h : (conjugateKernel q g k).val * g = g * k.val := inv_mul_cancel_right _ _
      change x.f (conjugateKernel q g k).val = P.first (q g) (x.f k.val)
      apply mul_right_cancel (b := x.f g)
      rw [← show x.f ((conjugateKernel q g k).val * g) =
            x.f (conjugateKernel q g k).val * x.f g by
              rw [x.law, MonoidHom.mem_ker.mp (conjugateKernel q g k).property,
                map_one, MulAut.one_apply], h, x.law, mul_comm]
    · have h := x.compat k.val
      rw [MonoidHom.mem_ker.mp k.property, map_one, MulAut.one_apply] at h
      exact mul_left_cancel (a := x.b) (by rw [mul_one]; exact h.symm)

private theorem norm_mem {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E]
    [Algebra K L] [FiniteDimensional K L] [FiniteDimensional K E]
    (i : E →ₐ[K] L) (z : Lˣ) :
    Units.map (Algebra.norm K) z ∈ (Units.map (Algebra.norm K (S := E))).range := by
  let : Algebra E L := i.toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  have : FiniteDimensional E L := FiniteDimensional.right K E L
  refine ⟨Units.map (Algebra.norm E) z, Units.ext ?_⟩
  change Algebra.norm K (Algebra.norm E (z : L)) = Algebra.norm K (z : L)
  exact Algebra.norm_norm

private theorem unramified {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
    (L : PadicField.{v} p) (g : K.Carrier →ₐ[Padic p] L.Carrier)
    (e : ReciprocityCandidate K) (he : GeometricWeilReciprocityRelation K K.canonicalTopologicalData e)
    (eL : ReciprocityCandidate L)
    (heL : GeometricWeilReciprocityRelation L L.canonicalTopologicalData eL) :
    letI := K.canonicalTopologicalData.topology
    letI := L.canonicalTopologicalData.topology
    ∀ ρ : K.Carrierˣ →ₜ* ℂˣ, (∀ b ∈ K.canonicalTopologicalData.unitSubgroup, ρ b = 1) →
      ∃ η : L.Carrierˣ →ₜ* ℂˣ, (∀ b ∈ L.canonicalTopologicalData.unitSubgroup, η b = 1) ∧
        ∀ y, η (reciprocityUnits L eL y)⁻¹ = ρ (reciprocityUnits K e (extensionWeilMap K L g y))⁻¹ := by
  let := K.canonicalTopologicalData.topology
  let := K.canonicalTopologicalData.valuativeRel
  let := K.canonicalTopologicalData.localField
  let := L.canonicalTopologicalData.topology
  intro ρ hρ
  obtain ⟨η, hη⟩ := descend L eL ((ρ.comp (ContinuousMonoidHom.inv _)).comp
    ((reciprocityUnits K e).comp (extensionWeilMap K L g)))
  refine ⟨η, ?_, hη⟩
  intro b hb
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective
    ((commutator (localWeilGroup L)).topologicalClosure) (eL.symm b⁻¹)
  have hb' : (reciprocityUnits L eL y)⁻¹ = b := by
    change QuotientGroup.mk y = eL.symm b⁻¹ at hy
    change (eL (QuotientGroup.mk y))⁻¹ = b
    rw [hy, ContinuousMulEquiv.apply_symm_apply, inv_inv]
  rw [← hb', L.canonicalTopologicalData.mem_unitSubgroup_iff_orderHom, map_inv,
    reciprocityUnits_order L eL ⟨heL.1, heL.2.1⟩, inv_eq_one] at hb
  rw [← hb', hη]
  apply hρ
  change (reciprocityUnits K e (extensionWeilMap K L g y))⁻¹ ∈ _
  rw [K.canonicalTopologicalData.mem_unitSubgroup_iff_orderHom, map_inv,
    reciprocityUnits_order K e ⟨he.1, he.2.1⟩, localDegree_extensionWeilMap, hb, one_pow, inv_one]

theorem split : Statement.{u,v} := by
  intro p _ F K f
  let := extensionAlgebra F K f
  let := extensionAlgebra_isScalarTower F K f
  let := extensionAlgebra_finiteDimensional F K f
  let := K.canonicalTopologicalData.topology
  intro h e he D θ σ hσ x
  let := h
  obtain ⟨χ, hχ⟩ := descend K e ((character x).comp (finiteGaloisQuotientKernelEquiv F K f h))
  have hk : ∀ k, character x k = χ (finiteGaloisKernelReciprocity F K f h e k) := by
    intro k
    obtain ⟨y, rfl⟩ := (finiteGaloisQuotientKernelEquiv F K f h).surjective k
    rw [finiteGaloisKernelReciprocity_apply]
    exact (hχ y).symm
  have hact (a : K.Carrier ≃ₐ[F.Carrier] K.Carrier) b :
      χ (Units.mapEquiv a.toRingEquiv.toMulEquiv b) = (terms D θ σ hσ).first a (χ b) := by
    obtain ⟨s, rfl⟩ := finiteGaloisQuotient_surjective F K f h a
    obtain ⟨k, rfl⟩ := finiteGaloisKernelReciprocity_surjective F K f h e b
    have hc := (conjugacy x s k).1
    rw [hk, hk, finiteGaloisKernelReciprocity_conjugateKernel F K f h e he] at hc
    exact hc
  have hd (b) : (terms D θ σ hσ).d (χ b) = 1 := by
    obtain ⟨k, rfl⟩ := finiteGaloisKernelReciprocity_surjective F K f h e b
    rw [← hk]
    exact (conjugacy x 1 k).2
  obtain ⟨φ, ρ, hφ, hφd, hρ, E, hE, ha, hg, hn⟩ :=
    PadicNorm.realize F K σ hσ χ hact hd
  refine ⟨χ, φ, E, hk, hact, hd, hφ, hφd, hE, ha, hg, ?_⟩
  intro L g
  let := extensionAlgebra K L g
  let := extensionAlgebra_finiteDimensional K L g
  let := L.canonicalTopologicalData.topology
  let := hE
  rintro ⟨i⟩ eL heL
  obtain ⟨η, hu, hη⟩ := unramified K L g e he eL heL ρ hρ
  refine ⟨η, hu, fun y => ?_⟩
  rw [hη, hk, finiteGaloisKernelReciprocity_apply,
    reciprocityUnits_extensionWeilMap K L g e he eL heL, ← map_inv]
  exact (hn _).mp (norm_mem i _)

end Langlands.Stabilization.Local.PadicSplitting
