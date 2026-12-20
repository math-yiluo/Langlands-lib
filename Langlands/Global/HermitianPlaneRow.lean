import Langlands.Global.HermitianPlaneBaseChange
import Langlands.Global.HermitianFrameRow
import Langlands.Global.PrincipalAdelesDiscreteProof

/-! # Adelic coordinates and discreteness for a diagonal block with a hyperbolic plane -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Langlands.Algebra Module Langlands.Automorphic.CuspidalWhittaker
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel
open NumberField RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

local notation "Af" => FiniteAdeles ℚ

/-- Vectors over a scalar extension, in the coordinates of the orthogonal sum. -/
abbrev planeSpaceOver (ι D S : Type) [Ring D] [Algebra ℚ D] [CommRing S] [Algebra ℚ S] :=
  (ι → S ⊗[ℚ] D) × (S ⊗[ℚ] D) × (S ⊗[ℚ] D)

/-- The underlying additive space at the real and finite adeles. -/
abbrev adelicPlaneSpace (ι D : Type) [Ring D] [Algebra ℚ D] :=
  planeSpaceOver ι D ℝ × planeSpaceOver ι D Af

variable {ι D : Type} [Ring D] [Algebra ℚ D]
local notation "V" => ((ι → D) × D × D)
local notation "Z" => adelicPlaneSpace ι D
local notation "tensorVec" => extendedFrameTensor (k := ℚ)

/-- Embed rational vectors simultaneously at both factors. -/
def planeVectorDiagonal : V →+ Z where
  toFun x := (tensorVec (1:ℝ) x, tensorVec (1:Af) x)
  map_zero' := by simp [extendedFrameTensor,Pi.zero_def]
  map_add' x y := by simp [extendedFrameTensor,TensorProduct.tmul_add,Pi.add_def]

/-- The diagonal vector subgroup. -/
def planeVectorLattice (ι D : Type) [Ring D] [Algebra ℚ D] :=
  (planeVectorDiagonal (ι := ι) (D := D)).range

theorem planeVectorDiagonal_injective : Function.Injective (planeVectorDiagonal (ι := ι) (D := D)) :=
  fun _ _ h => extendedFrameTensor_injective ℝ (congrArg Prod.fst h)

/-- Rational parametrization of the diagonal subgroup. -/
def planeVectorLatticeEquiv : V ≃+ planeVectorLattice ι D :=
  AddMonoidHom.ofInjective planeVectorDiagonal_injective

theorem planeVectorLatticeEquiv_apply (x : V) :
    (planeVectorLatticeEquiv x : Z) = planeVectorDiagonal x := rfl

variable [Fintype ι] {d : ℕ} (b : Basis (Fin d) ℚ ((ι → D) × D × D))
section Coordinates
variable (S : Type) [CommRing S] [Algebra ℚ S]

/-- Extend the rational basis and distribute the tensor product over the blocks. -/
def planeBasisOver : Basis (Fin d) S (planeSpaceOver ι D S) :=
  (b.baseChange S).map (planeTensorEquiv S)

theorem planeBasisOver_apply (i : Fin d) : planeBasisOver b S i = tensorVec (1:S) (b i) := by
  rw [planeBasisOver,Basis.map_apply,Basis.baseChange_apply,planeTensorEquiv_tmul]

theorem planeBasisOver_rational (x : V) (i : Fin d) :
    (planeBasisOver b S).equivFun (tensorVec (1:S) x) i = algebraMap ℚ S (b.equivFun x i) := by
  rw [← planeTensorEquiv_tmul,planeBasisOver,Basis.equivFun_apply,Basis.map_repr,
    LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,Basis.equivFun_apply,
    Basis.baseChange_repr_tmul,_root_.Algebra.smul_def,mul_one]

/-- The additive coordinate homeomorphism at a topological scalar ring. -/
def planeCoordinatesOver [TopologicalSpace S] [IsTopologicalRing S]
    [TopologicalSpace (S ⊗[ℚ] D)] [IsModuleTopology S (S ⊗[ℚ] D)] :
    planeSpaceOver ι D S ≃ₜ+ (Fin d → S) :=
  let := IsModuleTopology.isTopologicalAddGroup S (S ⊗[ℚ] D)
  let e := (planeBasisOver b S).equivFun
  { toAddEquiv := e.toAddEquiv
    continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
end Coordinates

local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩

/-- Write an adelic vector as a row in the given rational basis. -/
def planeRow : Z ≃ₜ+ RowVector ℚ d :=
  let r := planeCoordinatesOver b ℝ
  let u := planeCoordinatesOver b Af
  { toAddEquiv := (r.toAddEquiv.prodCongr u.toAddEquiv).trans (joinRow d).toAddEquiv
    continuous_toFun := (joinRow d).continuous.comp (r.continuous.prodMap u.continuous)
    continuous_invFun := (r.symm.continuous.prodMap u.symm.continuous).comp (joinRow d).symm.continuous }

theorem planeRow_diagonal (x : V) :
    planeRow b (planeVectorDiagonal x) = ratRow ℚ d (rationalRow d (b.equivFun x)) := by
  ext i j
  change joinAdele ((planeBasisOver b ℝ).equivFun (tensorVec (1:ℝ) x) j,
    (planeBasisOver b Af).equivFun (tensorVec (1:Af) x) j) = algebraMap ℚ (Adeles ℚ) (b.equivFun x j)
  rw [planeBasisOver_rational,planeBasisOver_rational,joinAdele_rational]

/-- The same coordinates on the diagonal subgroup take values in rational rows. -/
def planeRowIndex : planeVectorLattice ι D ≃ RatRow ℚ d :=
  (planeVectorLatticeEquiv.symm.toEquiv.trans b.equivFun.toEquiv).trans (rationalRow d)

theorem planeRow_lattice (γ : planeVectorLattice ι D) :
    planeRow b γ = ratRow ℚ d (planeRowIndex b γ) := by
  obtain ⟨x,rfl⟩ := planeVectorLatticeEquiv.surjective γ
  rw [planeVectorLatticeEquiv_apply,planeRow_diagonal]
  simp [planeRowIndex]

variable [Module.Finite ℚ D]

instance : Countable (planeVectorLattice ι D) := by
  let : Countable D := (finBasis ℚ D).equivFun.injective.countable
  exact planeVectorLatticeEquiv.surjective.countable

/-- Each coordinate of a diagonal vector lies in the discrete principal adeles. -/
theorem discrete_planeVectorLattice : DiscreteTopology (planeVectorLattice ι D) := by
  let e := finBasis ℚ V
  let m := finrank ℚ V
  have := principalAdeles_discreteTopology ℚ
  have hc (γ : planeVectorLattice ι D) (i : Fin 1) (k : Fin m) :
      planeRow e γ i k ∈ principalAdeles ℚ := by
    rw [planeRow_lattice]
    exact ⟨planeRowIndex e γ i k,rfl⟩
  let φ : planeVectorLattice ι D → Fin 1 → Fin m → principalAdeles ℚ :=
    fun γ i k => ⟨_,hc γ i k⟩
  apply DiscreteTopology.of_continuous_injective (f := φ)
  · refine continuous_pi fun i => continuous_pi fun k => Continuous.subtype_mk ?_ _
    exact (continuous_apply k).comp ((continuous_apply i).comp
      ((planeRow e).continuous.comp continuous_subtype_val))
  · intro x y he
    apply Subtype.ext
    apply (planeRow e).injective
    exact Matrix.ext fun i k => congrArg (fun z => (z i k).val) he

variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "G" => adelicPlaneIsometries θ c
local notation "j" => planeIsometryDiagonal θ c

/-- Componentwise action of the ambient isometry group. -/
def planeApply (g : G) (x : Z) : Z := (g.1.val x.1, g.2.val x.2)

omit [Module.Finite ℚ D] in
theorem planeApply_diagonal (g : pairingIsometries ℚ (extendedFramePair θ c)) (x : V) :
    planeApply θ c (j g) (planeVectorDiagonal x) = planeVectorDiagonal (g.val x) :=
  Prod.ext (extendPlaneIsometry_tmul θ c ℝ g 1 x) (extendPlaneIsometry_tmul θ c Af g 1 x)

omit [Module.Finite ℚ D] in
theorem continuous_planeApply (x : Z) : Continuous fun g : G => planeApply θ c g x := by
  let := IsModuleTopology.isTopologicalAddGroup ℝ A
  let := IsModuleTopology.isTopologicalAddGroup Af F
  exact ((continuous_pairingIsometry_eval ℝ _ x.1).comp continuous_fst).prodMk
    ((continuous_pairingIsometry_eval Af _ x.2).comp continuous_snd)

/-- A rational isometry is determined by its values on a finite basis of lattice vectors. -/
theorem isDiscrete_planeIsometryDiagonal : IsDiscrete ((j).range : Set G) := by
  rw [SetLike.isDiscrete_iff_discreteTopology]
  let e := finBasis ℚ V
  let m := finrank ℚ V
  have := discrete_planeVectorLattice (ι := ι) (D := D)
  have hc (γ : (j).range) (i : Fin m) :
      planeApply θ c γ.val (planeVectorDiagonal (e i)) ∈ planeVectorLattice ι D := by
    obtain ⟨_,g,rfl⟩ := γ
    rw [planeApply_diagonal]
    exact ⟨_,rfl⟩
  let φ : (j).range → Fin m → planeVectorLattice ι D := fun γ i => ⟨_,hc γ i⟩
  apply DiscreteTopology.of_continuous_injective (f := φ)
  · exact continuous_pi fun i => ((continuous_planeApply θ c
      (planeVectorDiagonal (e i))).comp continuous_subtype_val).subtype_mk _
  · rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ he
    apply Subtype.ext
    apply congrArg j
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply e.ext
    intro i
    have he' : planeApply θ c (j g) (planeVectorDiagonal (e i)) =
        planeApply θ c (j h) (planeVectorDiagonal (e i)) := congrArg (fun z => (z i).val) he
    rw [planeApply_diagonal,planeApply_diagonal] at he'
    exact planeVectorDiagonal_injective he'

end Langlands.Global.WeilSiegel
