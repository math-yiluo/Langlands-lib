import Langlands.Endoscopy.GenericIntertwining.ClassicalGLBlocks
import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocksProof
import Langlands.Endoscopy.GLNormalizationProof
import Langlands.Endoscopy.Parameter.LocalWDOperationsProof
import Langlands.Correspondence.AssemblyDeterminant

/-! # Comparing the signed block values with the general linear central action -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits CentralBlocks Aubert.General Correspondence Weil.Local
open Parameter Parameter.LocalKind GLNormalization
open scoped Classical

universe u v a b l g d

namespace GLBlocks

variable {n r : ℕ} {τ : Lattice n →+ Additive ℂˣ} {y : Lattice n}

theorem Coordinates.det {U : ComplexGL r} (h : Coordinates τ y U) :
    Matrix.GeneralLinearGroup.det U = (τ y).toMul := by
  induction h with
  | upper U ξ hu hd =>
    apply Units.ext
    change Matrix.det U.val = _
    rw [Matrix.det_of_isUpperTriangular hu, map_sum, toMul_sum, Units.coe_prod]
    exact Finset.prod_congr rfl (fun i _ => hd i)
  | conj C _ ih => rw [map_mul, map_mul, map_inv, mul_comm _ (Matrix.GeneralLinearGroup.det C)⁻¹,
      ← mul_assoc, inv_mul_cancel, one_mul, ih]
  | mul _ _ ih ik => rw [map_mul, ih, ik, map_add, toMul_add]
  | inv _ ih => rw [map_inv, ih, map_neg, toMul_neg]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {M : Type g} [Group M] {V : Type d} [AddCommGroup V] [Module ℂ V]

local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance (r : ℕ) : TopologicalSpace (GeneralLinear r F.Carrier) :=
  F.canonicalGeneralLinearTopology r
local instance (r : ℕ) : IsTopologicalGroup (GeneralLinear r F.Carrier) :=
  F.canonicalGeneralLinearTopologicalGroup r

/-- All choices of the isomorphism on the abelianization agree over minus one. -/
theorem reciprocity_neg_one {e : ReciprocityCandidate F} {w : localWeilGroup F}
    (hw : reciprocityHom F e w = -1) (e' : ReciprocityCandidate F) :
    reciprocityHom F e' w = -1 := by
  let f := e.symm.trans e'
  have hf : f (reciprocityHom F e w) = reciprocityHom F e' w :=
    congrArg e' (e.symm_apply_apply _)
  rw [← hf, hw]
  have hs : (f (-1) : F.Carrier) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow]
    simp [pow_two]
  rcases sq_eq_one_iff.mp hs with he | he
  · have hz : f (-1) = 1 := Units.ext he
    exact hz.trans (f.injective (hz.trans (map_one f).symm)).symm
  · exact Units.ext he

/-- The scalar action at minus one for the actual representative of an
Artin class, stated directly on the matrix parameter. -/
theorem scalar {c : FullMap.{u,v,a} F} (hc : IsFullCorrespondence F c)
    {s : ℕ+} (A : AutomorphicObject.{u,a} F s) (φ : LRep nonarchimedean (localWeilGroup F) s)
    (hA : automorphicClassOf F A = onLClasses F (artinMap F c) s (lClassOf φ))
    {e : ReciprocityCandidate F} {w : localWeilGroup F} (hw : reciprocityHom F e w = -1) :
    ∀ x : A.obj, A.obj.representation (GeneralLinear.scalar (-1)) x =
      (Matrix.GeneralLinearGroup.det (φ.val (w,1)) : ℂ) • x := by
  obtain ⟨_, _, e', _, _, _, _, hd⟩ := artin_correspondence F hc
  have ha := hd s (localWDClass F s (lClassOf φ)) w
  rw [reciprocity_neg_one F hw (artinReciprocity F e'),
    localWDClass_determinant, determinantLClass_apply φ w 1] at ha
  exact AssemblyDeterminant.centralActsBy_apply F ha A hA

theorem block_action {c : FullMap.{u,v,a} F} (hc : IsFullCorrespondence F c)
    (π : Representation ℂ M V) (m : M)
    (h : Submodule.span ℂ (generators F c π m τ y) = ⊤) (z : V) :
    π m z = ((τ y).toMul : ℂ) • z := by
  let S : Submodule ℂ V := LinearMap.ker (π m - ((τ y).toMul : ℂ) • LinearMap.id)
  have hs : Submodule.span ℂ (generators F c π m τ y) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,ι,A,φ,e,w,f,x,rfl,hA,hw,hφ,hf,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    change π (ι (GeneralLinear.scalar (-1))) (f x) = ((τ y).toMul : ℂ) • f x
    have he := scalar F hc A φ hA hw
    rw [hf, he, map_smul]
    rcases hφ with hp | hp
    · rw [hp.det]
    · have hx : x = (Matrix.GeneralLinearGroup.det (φ.val (w,1)) : ℂ) •
          (Matrix.GeneralLinearGroup.det (φ.val (w,1)) : ℂ) • x := by
        rw [← he x, ← he, ← Module.End.mul_apply, ← map_mul, ← map_mul]
        simp
      have hfx := congrArg f hx
      rw [map_smul, map_smul, hp.det, map_neg, toMul_neg] at hfx
      rw [hp.det, map_neg, toMul_neg]
      exact (show ((τ y).toMul : ℂ) • f x = _ by
        conv => lhs; rw [hfx]
        rw [← mul_smul, Units.mul_inv, one_smul]).symm
  rw [h] at hs
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs (Submodule.mem_top : z ∈ (⊤ : Submodule ℂ V))))

end GLBlocks

theorem classicalGLBlocks : ClassicalGLBlocksStatement.{u,v,a,b,l,g,d} := by
  intro p _ k n L B _ K _ _ G _ _ U D h τ V _ _ π hblock
  apply (classicalCentralBlocks L).2.2 h (-1) τ π
  intro i hi
  obtain ⟨m,F,c,hm,hc,hs⟩ := hblock i hi
  exact ⟨m,hm,GLBlocks.block_action F hc π m hs⟩

end Langlands.Endoscopy.GenericIntertwining
