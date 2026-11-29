import Langlands.GroupScheme.Lie.TorusAdjointRootData
import Langlands.GroupScheme.Reductive.SplitRootLieLineIndependentProof
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof
import Langlands.Algebra.HarishChandra.ParabolicIndependenceStatement

/-! # The Lie algebra of a maximal torus over the complex field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.GroupScheme.Lie

open Langlands.Algebra.HarishChandra

variable {k : Type u} [Field k] [Algebra ℂ k]

set_option maxHeartbeats 1200000

private def complexAlgebraEquiv (h : Function.Surjective (algebraMap ℂ k)) : ℂ ≃+* k :=
  RingEquiv.ofBijective (algebraMap ℂ k) ⟨(algebraMap ℂ k).injective, h⟩

/-- The Lie kernel of a group over the complex extension field, viewed over `ℂ`. -/
abbrev ComplexKernel (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] :=
  RestrictScalars ℂ k (Additive (lieKernel G k))

/-- The differential of a morphism over the complex extension field, with scalars restricted
to `ℂ`. -/
def targetMapComplexLieHom
    {G A : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom A.X.hom] (i : A ⟶ G) :
    ComplexKernel A →ₗ⁅ℂ⁆ ComplexKernel G := by
  let f := targetMapLinear i k
  exact
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun c x => f.map_smul (algebraMap ℂ k c)
        (RestrictScalars.addEquiv ℂ k (Additive (lieKernel A k)) x)
      map_lie' := fun {x y} => targetMapLinear_lie i x y }

section Weights

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
    (i : T.toGrp ⟶ G)

local notation "L" => Additive (lieKernel G k)
local notation "Lcomplex" => ComplexKernel G
local notation "H" => LieHom.range (targetMapLieHom i k)
local notation "Hcomplex" => LieHom.range (targetMapComplexLieHom i)

private def weightUp (χ : Hcomplex → ℂ) : H → k :=
  fun Y => algebraMap ℂ k (χ Y)

private def weightDown (e : ℂ ≃+* k) (χ : H → k) : Hcomplex → ℂ :=
  fun Y => e.symm (χ Y)

private theorem mem_complexWeightSpace_iff (χ : Hcomplex → ℂ) (x : Lcomplex) :
    x ∈ LieModule.weightSpace Lcomplex χ ↔
      (show L from x) ∈ LieModule.weightSpace L (weightUp i χ) :=
  (LieModule.mem_weightSpace χ x).trans
    (LieModule.mem_weightSpace (weightUp i χ) (show L from x)).symm

private theorem weightUp_ne_zero {χ : Hcomplex → ℂ} (hχ : χ ≠ 0) : weightUp i χ ≠ 0 := by
  intro hz
  apply hχ
  funext Y
  apply (algebraMap ℂ k).injective
  simpa only [weightUp, Pi.zero_apply, map_zero] using congrFun hz Y

private theorem weightUp_ne_bot {χ : Hcomplex → ℂ}
    (hχ : LieModule.weightSpace Lcomplex χ ≠ ⊥) :
    LieModule.weightSpace L (weightUp i χ) ≠ ⊥ := by
  intro hz
  apply hχ
  apply eq_bot_iff.mpr
  intro x hx
  have hx' := (mem_complexWeightSpace_iff i χ x).mp hx
  rw [hz, LieSubmodule.mem_bot] at hx'
  rw [LieSubmodule.mem_bot]
  exact hx'

variable [Mono i.hom.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1400000 in
private theorem iSup_complexWeightSpace_eq_top (hT : IsSplitTorus T.toGrp)
    (h : Function.Surjective (algebraMap ℂ k)) :
    (⨆ χ : Hcomplex → ℂ, LieModule.weightSpace Lcomplex χ) = ⊤ := by
  let M := (⨆ χ : Hcomplex → ℂ, LieModule.weightSpace Lcomplex χ)
  let W : Submodule k L :=
    { carrier := (M : Set Lcomplex)
      zero_mem' := M.zero_mem
      add_mem' := fun hx hy => M.add_mem hx hy
      smul_mem' := fun c x hx => by
        obtain ⟨a, rfl⟩ := h c
        exact M.smul_mem a hx }
  have hW : (⨆ α : characterLattice T, weightSpace i α) ≤ W := by
    refine iSup_le fun α x hx => ?_
    let e := complexAlgebraEquiv h
    let χ := weightDown i e (torusWeightDifferential i α)
    have hχ : weightUp i χ = torusWeightDifferential i α :=
      funext fun Y => e.apply_symm_apply _
    have hx' : x ∈ LieModule.weightSpace L (weightUp i χ) := by
      rw [hχ]
      exact mem_adjointWeightSpace_of_mem_torusWeightSpace i hx
    exact (le_iSup (LieModule.weightSpace Lcomplex) χ) ((mem_complexWeightSpace_iff i χ x).mpr hx')
  classical
  rw [(isInternal_weightSpace_of_isSplitTorus k G T hT i).submodule_iSup_eq_top] at hW
  exact eq_top_iff.mpr fun x _ => hW (show (show L from x) ∈ (⊤ : Submodule k L)
    from Submodule.mem_top)

variable [CharZero k]

set_option maxHeartbeats 1300000 in
private theorem complexWeightSpace_zero_eq_range (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i) :
    (LieModule.weightSpace Lcomplex (0 : Hcomplex → ℂ)).toSubmodule = (Hcomplex).toSubmodule := by
  ext x
  have h0 : weightUp i 0 = 0 := by
    funext Y
    exact map_zero (algebraMap ℂ k)
  exact (mem_complexWeightSpace_iff i 0 x).trans (by
    rw [h0]
    change x ∈ (LieModule.weightSpace L (0 : H → k)).toSubmodule ↔ x ∈ (H).toSubmodule
    rw [adjointWeightSpace_zero_eq_torusRange i hG hT hi])

set_option maxHeartbeats 1400000 in
private theorem finrank_complexWeightSpace (hG : IsConnectedReductive G)
    (hT : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    (h : Function.Surjective (algebraMap ℂ k))
    (χ : Hcomplex → ℂ) (hχ : χ ≠ 0) (hspace : LieModule.weightSpace Lcomplex χ ≠ ⊥) :
    Module.finrank ℂ (LieModule.weightSpace Lcomplex χ) = 1 := by
  obtain ⟨α, hα, hweight⟩ := exists_root_of_adjointWeight i hT
    (weightUp_ne_zero i hχ) (weightUp_ne_bot i hspace)
  obtain ⟨e⟩ := splitRootLieLine_independent k G hG T hT i hi α hα
  have hm (x : Lcomplex) :
      (show L from x) ∈ weightSpace i α ↔ x ∈ LieModule.weightSpace Lcomplex χ := by
    rw [mem_complexWeightSpace_iff, ← hweight]
    exact (SetLike.ext_iff.mp (adjointWeightSpace_eq_torusWeightSpace i hT α) (show L from x)).symm
  let c := complexAlgebraEquiv h
  let toComplex (x : weightSpace i α) : LieModule.weightSpace Lcomplex χ :=
    ⟨show Lcomplex from x.val, (hm (show Lcomplex from x.val)).mp x.property⟩
  let toField (x : LieModule.weightSpace Lcomplex χ) : weightSpace i α :=
    ⟨show L from x.val, (hm x.val).mpr x.property⟩
  let eC : ℂ ≃ₗ[ℂ] LieModule.weightSpace Lcomplex χ :=
    { toFun := fun z => toComplex (e (c z))
      invFun := fun x => c.symm (e.symm (toField x))
      left_inv := fun z => (congrArg c.symm (e.symm_apply_apply (c z))).trans (c.symm_apply_apply z)
      right_inv := fun x => Subtype.ext (by
        change (e (c (c.symm (e.symm (toField x))))).val = (toField x).val
        rw [c.apply_symm_apply, e.apply_symm_apply])
      map_add' := fun a b => Subtype.ext (by
        change (e (c (a + b))).val = (e (c a)).val + (e (c b)).val
        rw [map_add, map_add, Submodule.coe_add])
      map_smul' := fun a b => Subtype.ext (by
        change (e (c (a * b))).val = c a • (e (c b)).val
        rw [map_mul, ← smul_eq_mul (c a) (c b), map_smul, Submodule.coe_smul]) }
  simpa only [Module.finrank_self] using eC.finrank_eq.symm

set_option maxHeartbeats 1600000 in
/-- A maximal torus of a connected reductive group over the complex extension field gives a
split Cartan subalgebra in the complex Lie kernel. -/
theorem isSplitCartan_complexTorusRange [IsAlgClosed k] (hG : IsConnectedReductive G)
    (hi : IsMaximalTorus i) (h : Function.Surjective (algebraMap ℂ k)) : IsSplitCartan Hcomplex := by
  have hT : IsSplitTorus T.toGrp := hi.1.isRelativeTorus.isSplitTorus_of_isAlgClosed
  have hzero := complexWeightSpace_zero_eq_range i hG hT hi
  refine ⟨?_, iSup_complexWeightSpace_eq_top i hT h, hzero,
    finrank_complexWeightSpace i hG hT hi h, ?_, ?_⟩
  · refine ⟨fun x y => Subtype.ext ?_⟩
    have hy : (y : Lcomplex) ∈ LieModule.weightSpace Lcomplex (0 : Hcomplex → ℂ) := by
      change (y : Lcomplex) ∈ (LieModule.weightSpace Lcomplex (0 : Hcomplex → ℂ)).toSubmodule
      rw [hzero]
      exact y.property
    change ⁅x, (y : Lcomplex)⁆ = (0 : Lcomplex)
    simpa only [Pi.zero_apply, zero_smul] using
      (LieModule.mem_weightSpace (0 : Hcomplex → ℂ) (y : Lcomplex)).mp hy x
  · intro χ hχ hspace
    obtain ⟨α, hα, hαχ⟩ := exists_root_of_adjointWeight i hT
      (weightUp_ne_zero i hχ) (weightUp_ne_bot i hspace)
    obtain ⟨e, he, f, hf, h, hbr, htwo⟩ := exists_adjointRootTriple i hG hT hi hα
    have he' : e ∈ LieModule.weightSpace Lcomplex χ :=
      (mem_complexWeightSpace_iff i χ e).mpr (hαχ ▸ he)
    have hf' : f ∈ LieModule.weightSpace Lcomplex (-χ) := by
      apply (mem_complexWeightSpace_iff i (-χ) f).mpr
      rw [hαχ] at hf
      have hneg : weightUp i (-χ) = -weightUp i χ := funext fun Y => map_neg (algebraMap ℂ k) (χ Y)
      rw [hneg]
      exact hf
    refine ⟨e, he', f, hf', h, hbr, ?_⟩
    have heval := congrFun hαχ h
    rw [htwo] at heval
    apply (algebraMap ℂ k).injective
    simpa only [weightUp, map_ofNat] using heval.symm
  · intro χ hχ hspace c hc hsc
    have hcχ : c • χ ≠ 0 := (smul_ne_zero hc hχ)
    obtain ⟨α, ha, haχ⟩ := exists_root_of_adjointWeight i hT
      (weightUp_ne_zero i hχ) (weightUp_ne_bot i hspace)
    obtain ⟨β, hb, hbχ⟩ := exists_root_of_adjointWeight i hT
      (weightUp_ne_zero i hcχ) (weightUp_ne_bot i hsc)
    have hprop : torusWeightDifferential i β =
        (algebraMap ℂ k c) • torusWeightDifferential i α := by
      rw [haχ, hbχ]
      funext Y
      exact map_mul (algebraMap ℂ k) c (χ Y)
    rcases adjointRoot_smul_eq_one_or_neg_one i hG hT hi ha hb hprop with hw | hw
    · exact Or.inl ((algebraMap ℂ k).injective (by simpa only [map_one] using hw))
    · exact Or.inr ((algebraMap ℂ k).injective (by simpa only [map_neg, map_one] using hw))

end Weights

end Langlands.GroupScheme.Lie
