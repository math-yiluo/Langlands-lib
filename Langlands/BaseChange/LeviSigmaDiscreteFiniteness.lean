import Langlands.BaseChange.SquareIntegrableFixedLevelFiniteness
import Langlands.Representation.Tensor.ProductFiltration

/-! # Fixed-level finiteness for products of σ-discrete series -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E] {n : ℕ} (σ : E ≃ₐ[F] E) (B : BlockShape n)

/-- The actual Levi representation is equivalent to an external tensor product
of σ-discrete series in its positive-rank GL blocks. -/
def HasSigmaDiscreteBlockFactors (P : SmoothRep.{0,v,z} ℂ (B.Levi E)) : Prop :=
  ∃ A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E),
    (∀ i, IsSigmaDiscreteSeries σ (B.size i) (A i).representation) ∧
      Nonempty (P.representation.Equiv (B.blockTensor (fun i => (A i).representation)))

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] [TopologicalSpace F] [IsModuleTopology F E] in
private theorem blockFixedVectors_ne_bot
    (K : OpenSubgroup (B.Levi E))
    (J : ∀ i, OpenSubgroup (GeneralLinear (B.size i) E))
    (hJ : Subgroup.pi Set.univ (fun i => (J i).toSubgroup) ≤ K.toSubgroup)
    (A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E))
    (hA : fixedVectors (B.blockTensor (fun i => (A i).representation)) K.toSubgroup ≠ ⊥)
    (i : Fin B.length) :
    fixedVectors (A i).representation (J i).toSubgroup ≠ ⊥ := by
  intro hbot
  apply hA
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  let ρ := fun i => (A i).representation
  have hx' := fixedVectors_antitone (B.blockTensor ρ) hJ hx
  obtain ⟨y, hy⟩ := FiniteTensor.fixedVectors_external_le ρ
    (fun j => (J j).toSubgroup) hx'
  have hzero : PiTensorProduct.map (fun j => (fixedVectors (ρ j) (J j).toSubgroup).subtype) =
      0 := by
    apply PiTensorProduct.ext
    ext w
    rw [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
      LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
    apply (PiTensorProduct.tprod ℂ).map_coord_zero i
    exact (Submodule.eq_bot_iff _).mp hbot _ (w i).property
  rw [hzero, LinearMap.zero_apply] at hy
  exact hy.symm

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] [TopologicalSpace F] [IsModuleTopology F E] in
private theorem blockTensor_twist
    (A : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E))
    (χ : ∀ i, GeneralLinear (B.size i) E →* ℂˣ) :
    B.blockTensor (fun i => twist (χ i) (A i).representation) =
      twist (∏ i, (χ i).comp (Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) E) i))
        (B.blockTensor (fun i => (A i).representation)) := by
  ext g : 1
  apply PiTensorProduct.ext
  ext x
  change FiniteTensor.external (fun i => twist (χ i) (A i).representation)
    g (PiTensorProduct.tprod ℂ x) =
    ((∏ i, (χ i).comp (Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) E) i)) g : ℂˣ) •
      FiniteTensor.external (fun i => (A i).representation) g (PiTensorProduct.tprod ℂ x)
  rw [FiniteTensor.external_tprod, FiniteTensor.external_tprod]
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
  change PiTensorProduct.tprod ℂ (fun i => (χ i (g i) : ℂ) • (A i).representation (g i) (x i)) =
    ((∏ i, χ i (g i) : ℂˣ) : ℂ) • PiTensorProduct.tprod ℂ (fun i => (A i).representation (g i) (x i))
  rw [MultilinearMap.map_smul_univ, Units.coe_prod]

omit [ValuativeRel E] [IsNonarchimedeanLocalField E] [TopologicalSpace F] [IsModuleTopology F E] in
/-- The external tensor of invariant unramified twists is an invariant
unramified twist of the external tensor. -/
theorem blockTensor_isUnramifiedTwistOf
    (A Q : ∀ i, SmoothRep.{0,v,z} ℂ (GeneralLinear (B.size i) E))
    (h : ∀ i, IsUnramifiedTwistOf (entrywiseAut σ (B.size i))
      (Q i).representation (A i).representation) :
    IsUnramifiedTwistOf (leviAut σ B) (B.blockTensor fun i => (Q i).representation)
      (B.blockTensor fun i => (A i).representation) := by
  choose χ hχ hσ he using h
  let p (i : Fin B.length) := Pi.evalMonoidHom (fun j => GeneralLinear (B.size j) E) i
  let ψ : B.Levi E →* ℂˣ := ∏ i, (χ i).comp (p i)
  have hψ (g : B.Levi E) : ψ g = ∏ i, χ i (g i) := by
    simp [ψ, p]
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro K hK g hg
    rw [hψ]
    apply Finset.prod_eq_one
    intro i _
    exact hχ i (K.map (p i)) (hK.image (continuous_apply i)) (g i) ⟨g, hg, rfl⟩
  · intro g
    simp only [hψ, leviAut_apply, hσ]
  · let e := FiniteTensorFiltration.externalCongr (fun i => Classical.choice (he i))
    change Nonempty ((B.blockTensor fun i => (A i).representation).Equiv
      (twist ψ (B.blockTensor fun i => (Q i).representation)))
    rw [← blockTensor_twist B Q χ]
    exact ⟨e⟩

private def HasFiniteLeviSigmaDiscreteTwistCover (K : OpenSubgroup (B.Levi E)) : Prop :=
  ∃ S : Finset (SmoothRep.{0,v,z} ℂ (B.Levi E)),
    (∀ Q ∈ S, HasSigmaDiscreteBlockFactors σ B Q ∧ Q.IsAdmissible ∧
      Q.IsIrreducible ∧ IsLeviSigmaStable σ B Q.representation) ∧
    ∀ P : SmoothRep.{0,v,z} ℂ (B.Levi E),
      HasSigmaDiscreteBlockFactors σ B P →
      fixedVectors P.representation K.toSubgroup ≠ ⊥ →
      ∃ Q ∈ S, IsUnramifiedTwistOf (leviAut σ B) Q.representation P.representation

/-- Fixed-level orbit finiteness for Levi representations formed as external
products of σ-discrete factors. -/
def LeviSigmaDiscreteFixedLevelFinitenessStatement.{u',v',z'} : Prop :=
  ∀ (F : Type u') [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v') [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (l n : ℕ), IsCyclicAlgebra σ l →
    ∀ (B : BlockShape n) (K : OpenSubgroup (B.Levi E)),
      HasFiniteLeviSigmaDiscreteTwistCover.{u',v',z'} σ B K

/-- The coordinate pullbacks of the ambient level detect fixed vectors in every
factor. Take the product of their finite orbit covers. -/
theorem leviSigmaDiscreteFixedLevelFiniteness :
    LeviSigmaDiscreteFixedLevelFinitenessStatement.{u,v,z} := by
  classical
  intro F _ _ _ _ _ E _ _ _ _ _ _ σ l n hE B K
  let J (i : Fin B.length) : OpenSubgroup (GeneralLinear (B.size i) E) := K.comap
    (MonoidHom.mulSingle (fun j => GeneralLinear (B.size j) E) i) (continuous_mulSingle i)
  have hJ : Subgroup.pi Set.univ (fun i => (J i).toSubgroup) ≤ K.toSubgroup := by
    intro g hg
    exact Subgroup.pi_mem_of_mulSingle_mem g (fun i => hg i (Set.mem_univ i))
  have hcover (i : Fin B.length) : HasFiniteSigmaDiscreteTwistCover.{u,v,z} E σ (B.size i) (J i) :=
    sigmaDiscreteFixedLevelTwistFiniteness F E σ l (B.size i) hE (B.positive i) (J i)
  choose S hS hfin using hcover
  let Q (j : ∀ i, S i) : SmoothRep.{0,v,z} ℂ (B.Levi E) :=
    FiniteTensor.externalSmoothObject (fun i => (j i).val)
  refine ⟨Finset.univ.image Q, ?_, ?_⟩
  · intro R hR
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
    have hd (i : Fin B.length) := hS i (j i).val (j i).property
    let ρ := fun i => (j i).val.representation
    have hA (i : Fin B.length) : IsAdmissible (ρ i) := (hd i).1
    let : ∀ i, (ρ i).IsIrreducible := fun i => (hd i).2.1
    refine ⟨⟨fun i => (j i).val, hd, ⟨Representation.Equiv.refl _⟩⟩,
      FiniteTensor.isAdmissible_external ρ hA, ?_, ?_⟩
    · exact FiniteTensor.isIrreducible_external ρ
        (fun i φ => (admissibleSchur_scalarEndomorphism _ (hA i) (hd i).2.1 φ).exists)
    · exact isLeviSigmaStable_blockTensor σ B (fun i => Classical.choice (hd i).2.2.2.1)
  · intro P ⟨A, hd, ⟨e⟩⟩ hP
    have hv := (fixedVectors_ne_bot_iff_of_equiv e K.toSubgroup).mp hP
    have ha (i : Fin B.length) := blockFixedVectors_ne_bot B K J hJ A hv i
    choose R hR htw using fun i => hfin i (A i) (hd i) (ha i)
    let j : ∀ i, S i := fun i => ⟨R i, hR i⟩
    refine ⟨Q j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
    obtain ⟨χ, hχ, hχσ, ⟨e'⟩⟩ := blockTensor_isUnramifiedTwistOf σ B A R htw
    exact ⟨χ, hχ, hχσ, ⟨e.trans e'⟩⟩

end Langlands.BaseChange
