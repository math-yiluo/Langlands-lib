import Langlands.Ngo.BorelLine
import Langlands.Ngo.PrincipalBorelIdentificationProof
import Langlands.Ngo.PrincipalHeightProof
import Langlands.Ngo.ToralCentralizerProof
import Langlands.Ngo.ToralTangentProof
import Langlands.Ngo.ToralRootPrimeProof
import Langlands.GroupScheme.Absolute.BorelConjugacyProof
import Langlands.GroupScheme.Absolute.BruhatCoveringProof
import Langlands.GroupScheme.Rational.ClassFunctionsTorusDensity
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Dynamic.LimitMap
import Mathlib.Algebra.Module.Submodule.Union

/-! # Stabilizers on lines in a Borel via the Bruhat decomposition -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
namespace BorelLine

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "L" => Additive (lieKernel G k)
local notation "B" => SubgroupFunctor.range (principalBorelHom p)
local notation "U" => Dynamic.unipotent p.positiveGm
local notation "T" => SubgroupFunctor.range p.inclusion

private theorem borel_eq : B = Dynamic.parabolic p.positiveGm := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  exact (Dynamic.Affine.isRepresentedBy_parabolicHom p.positiveGm).2

private theorem torus_le : T ≤ B := by
  rw [borel_eq, ← p.centralizer_positiveGm]
  exact Dynamic.centralizer_le_parabolic _

private theorem commutator {W : Over (Spec (CommRingCat.of k))} {a b : W ⟶ G.X}
    (ha : a ∈ (B).carrier W) (hb : b ∈ (B).carrier W) :
    a * b * a⁻¹ * b⁻¹ ∈ (U).carrier W := by
  rw [borel_eq] at ha hb
  obtain ⟨s, hs⟩ := Dynamic.exists_hasLimit p.positiveGm ha
  obtain ⟨t, ht⟩ := Dynamic.exists_hasLimit p.positiveGm hb
  have hs' := hs.mem_centralizer p.positiveGm
  have ht' := ht.mem_centralizer p.positiveGm
  rw [p.centralizer_positiveGm] at hs' ht'
  have he : s * t = t * s := by
    obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp hs'
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp ht'
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  have h := ((hs.mul _ ht).mul _ hs.inv).mul _ ht.inv
  rw [he, mul_inv_cancel_right, mul_inv_cancel] at h
  exact h

/-- Sum of all nonzero torus weight spaces, including those of negative height. -/
private def offDiagonal : Submodule k L :=
  ⨆ χ, ⨆ _ : χ ≠ 0, weightSpace p.inclusion χ

private theorem unipotent_le : (U).lie k ≤ offDiagonal p := by
  rw [← p.isRepresentedBy_positiveUnipotentHom.2]
  change principalUnipotentLie p ≤ _
  rw [principalUnipotentLie_eq_iSup]
  refine iSup_le fun n => ?_
  rw [principalGrade, ite_eq_right (by omega)]
  refine iSup₂_le fun i _ => ?_
  unfold offDiagonal
  exact le_iSup₂_of_le (p.rootDatum.root i) (p.rootDatum.ne_zero i) le_rfl

private theorem borel_action {t z : L} (ht : t ∈ (T).lie k) (hz : z ∈ (U).lie k)
    {b : Lie.AffinePoints G k} (hb : b ∈ (B).carrier _) :
    adjoint G k b (t + z) - t ∈ offDiagonal p := by
  have htz : t + z ∈ (B).lie k := by
    apply add_mem (SubgroupFunctor.lie_mono k (torus_le p) ht)
    rw [borel_eq]
    exact SubgroupFunctor.lie_mono k (Dynamic.unipotent_le_parabolic p.positiveGm) hz
  have hd : adjoint G k b (t + z) - (t + z) ∈ (U).lie k := by
    have hc : Lie.constant G b ∈ (B).carrier _ := (B).comp_mem _ hb
    exact commutator p hc htz
  apply unipotent_le p
  simpa only [sub_add_eq_sub_sub, sub_add_cancel] using add_mem hd hz

private theorem normalizer_action (n : normalizerPoints p.inclusion) :
    (offDiagonal p).map (basePointAdjoint n.val) ≤ offDiagonal p := by
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  unfold offDiagonal
  simp only [Submodule.map_iSup]
  refine iSup_le fun χ => iSup_le fun hχ => ?_
  rw [map_weightSpace_weylAction n χ]
  exact le_iSup₂_of_le _ (mt (weylAction p.inclusion n).map_eq_zero_iff.mp hχ) le_rfl

/-- If the toral component survives a normalizer action unchanged, the normalizer
element fixes that component. -/
private theorem weight_zero (n : normalizerPoints p.inclusion) {t z : L}
    (ht : t ∈ (T).lie k) (hz : z ∈ offDiagonal p)
    (h : basePointAdjoint n.val (t + z) - t ∈ offDiagonal p) :
    basePointAdjoint n.val t = t := by
  classical
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  have hd : Disjoint (weightSpace p.inclusion 0) (offDiagonal p) :=
    iSupIndep_def.mp (isInternal_weightSpace_of_isSplitTorus k G p.torus p.isSplitTorus
      p.inclusion).submodule_iSupIndep 0
  have ht' : t ∈ weightSpace p.inclusion 0 := by
    rw [← principalGrade_zero_eq_weightSpace p, principalGrade, ite_eq_left rfl]
    exact ht
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp hd
  · apply sub_mem _ ht'
    have hnt : basePointAdjoint n.val t ∈
        (weightSpace p.inclusion 0).map (basePointAdjoint n.val) := ⟨t, ht', rfl⟩
    rwa [map_weightSpace_weylAction n, (weylAction p.inclusion n).map_zero] at hnt
  · rw [map_add, add_sub_right_comm] at h
    have hnz := normalizer_action p n (Submodule.mem_map_of_mem hz)
    simpa only [add_sub_cancel_right] using sub_mem h hnz

private theorem bruhat [IsAlgClosed k] (g : Lie.AffinePoints G k) :
    ∃ (b₁ b₂ : Lie.AffinePoints G k) (n : normalizerPoints p.inclusion),
      b₁ ∈ (B).carrier _ ∧ b₂ ∈ (B).carrier _ ∧
      g = b₁ * (G.constantPoint n.val (TorusConjugation.baseTest k) * b₂) := by
  obtain ⟨x, y, n, hg⟩ := absoluteBruhatCovering k G p.isConnectedReductive _ p.torus
    (principalBorelHom p) p.inclusion (principalBorelIdentification k G p).2.1
    (TorusConjugation.basePoint g)
  have hm (a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (principalBorel p).X) :
      G.constantPoint (a ≫ (principalBorelHom p).hom.hom) (TorusConjugation.baseTest k) ∈
        (B).carrier _ := (B).comp_mem _ (SubgroupFunctor.mem_range.mpr ⟨a, rfl⟩)
  refine ⟨_, _, n, hm x, hm y, ?_⟩
  rw [← TorusConjugation.constantPoint_basePoint g, hg, constantPoint_mul,
    constantPoint_mul, mul_assoc]

private theorem containment [IsAlgClosed k] {t z : L} (ht : t ∈ (T).lie k) (hz : z ∈ (U).lie k)
    (hreg : ∀ a : Lie.AffinePoints G k, adjoint G k a t = t → a ∈ (T).carrier _)
    (g : Lie.AffinePoints G k) (hg : adjoint G k g (t + z) = t + z) : g ∈ (B).carrier _ := by
  obtain ⟨b₁, b₂, n, h₁, h₂, hd⟩ := bruhat p g
  rw [hd]
  refine ((B).carrier _).mul_mem h₁ (((B).carrier _).mul_mem
    (torus_le p _ (hreg _ ?_)) h₂)
  apply weight_zero p n ht (borel_action p ht hz h₂)
  have he := congrArg (adjoint G k b₁⁻¹) hg
  rw [← Module.End.mul_apply, ← map_mul, hd, inv_mul_cancel_left, map_mul,
    Module.End.mul_apply] at he
  rw [add_sub_cancel, basePointAdjoint, he]
  exact borel_action p ht hz (((B).carrier _).inv_mem h₁)

section Tangents

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom S.toGrp.X.hom]

private theorem vanishes (α : characterLattice S) (ξ : Additive (lieKernel S.toGrp k)) :
    Lie.targetMapLinear (CommGroupScheme.groupHom α) k ξ = 0 ↔
      (Lie.characterValue α ξ.toMul.val : DualNumber k).snd = 0 := by
  let y := Lie.targetMap (CommGroupScheme.groupHom α) k ξ.toMul
  let e := Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k (DualNumber k))
  have hy : Lie.reduction (Gm (Spec (CommRingCat.of k))).toGrp y.val = 1 := y.property
  have h := Gm.affineUnitsEquiv_naturality (CommRingCat.of k)
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)) y.val
  change Gm.affineUnitsEquiv _ _ (Lie.reduction (Gm (Spec (CommRingCat.of k))).toGrp y.val) =
    _ at h
  rw [hy, map_one] at h
  have hf : (e y.val : DualNumber k).fst = 1 := (congrArg (fun z : kˣ => z.val) h).symm
  change Additive.ofMul y = 0 ↔ (e y.val : DualNumber k).snd = 0
  constructor
  · intro hz
    have he : y.val = 1 := congrArg (fun z => (Additive.toMul z).val) hz
    rw [he, map_one]
    rfl
  · intro hs
    apply Additive.toMul.injective
    apply Subtype.ext
    change y.val = 1
    apply e.injective
    rw [map_one]
    exact Units.ext (TrivSqZeroExt.ext hf hs)

private theorem generic_line {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (x v : V) (hv : f v ≠ 0) :
    ∀ᶠ c : k in cofinite, f (x + c • v) ≠ 0 := by
  rw [eventually_cofinite]
  apply Set.Subsingleton.finite
  intro c hc d hd
  simp only [Set.mem_ofPred_eq, not_ne_iff, map_add, map_smul] at hc hd
  exact smul_left_injective k hv (add_left_cancel (hc.trans hd.symm))

end Tangents

local notation "LT" => Additive (lieKernel p.torus.toGrp k)

private theorem perturb [Infinite k] [IsAffineHom p.torus.toGrp.X.hom]
    (hc : GoodCharacteristic k p.base) (ξ : LT) :
    ∃ v : LT, ∀ᶠ c : k in cofinite, ∀ i : p.rootIndex,
      (Lie.characterValue (p.rootDatum.root i) (ξ + c • v).toMul.val : DualNumber k).snd ≠ 0 := by
  let f := fun i => Lie.targetMapLinear (CommGroupScheme.groupHom (p.rootDatum.root i)) k
  have hker (i : p.rootIndex) : LinearMap.ker (f i) ≠ ⊤ := by
    intro he
    have h : Additive.ofMul (Lie.cocharacterTangent (p.rootDatum.coroot i)) ∈
        LinearMap.ker (f i) := by rw [he]; exact Submodule.mem_top
    have h0 := (vanishes (p.rootDatum.root i) _).mp (LinearMap.mem_ker.mp h)
    have hpair : latticePairing p.torus (p.rootDatum.root i) (p.rootDatum.coroot i) = 2 := by
      rw [← p.isRootDatum.1]
      exact p.rootDatum.root_coroot_two i
    change (Lie.characterValue (p.rootDatum.root i)
      (Lie.cocharacterTangent (p.rootDatum.coroot i)).val : DualNumber k).snd = 0 at h0
    rw [Lie.characterValue_cocharacterTangent_snd, hpair, Int.cast_ofNat] at h0
    exact hc.two_ne_zero i h0
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hker
  refine ⟨v, eventually_all.mpr fun i => ?_⟩
  exact (generic_line (f i) ξ v (fun h => hv i (LinearMap.mem_ker.mpr h))).mono
    fun _ h => mt (vanishes _ _).mpr h

private theorem toral_mem (ξ : LT) : toralVector p ξ.toMul ∈ (T).lie k := by
  exact SubgroupFunctor.mem_range.mpr ⟨ξ.toMul.val, rfl⟩

private theorem split (X : L) (hX : X ∈ (B).lie k) :
    ∃ (ξ : LT) (z : L), z ∈ (U).lie k ∧ X = toralVector p ξ.toMul + z := by
  change X ∈ principalBorelLie p at hX
  rw [principalBorelLie_eq_iSup, ← sup_iSup_nat_succ (fun n : ℕ => principalGrade p n)] at hX
  simp only [Nat.cast_zero, Nat.cast_succ, ← principalUnipotentLie_eq_iSup] at hX
  obtain ⟨t, ht, z, hz, rfl⟩ := Submodule.mem_sup.mp hX
  let := p.isSplitTorus.isAffineHom
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  rw [principalGrade, ite_eq_left rfl, SubgroupFunctor.lie_eq_range _ _ p.inclusion
    ⟨Over.mono_of_mono_left _, rfl⟩] at ht
  obtain ⟨ξ, rfl⟩ := ht
  exact ⟨ξ, z, by rw [← p.isRepresentedBy_positiveUnipotentHom.2]; exact hz, rfl⟩

private theorem principal [IsAlgClosed k] (hcent : ToralCentralizerStatement.{u})
    (hc : GoodCharacteristic k p.base) (X : L) (hX : X ∈ (B).lie k) :
    ∃ Y ∈ (B).lie k, ∀ᶠ c : k in cofinite, ∀ g : Lie.AffinePoints G k,
      adjoint G k g (X + c • Y) = X + c • Y → g ∈ (B).carrier _ := by
  classical
  let := p.isSplitTorus.isAffineHom
  let := Fintype.ofFinite p.rootIndex
  obtain ⟨ξ, z, hz, rfl⟩ := split p X hX
  obtain ⟨v, hv⟩ := perturb p hc ξ
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  refine ⟨toralVector p v.toMul, SubgroupFunctor.lie_mono k (torus_le p) (toral_mem p v),
    hv.mono fun c h => ?_⟩
  let w := ξ + c • v
  have hw : toralVector p ξ.toMul + z + c • toralVector p v.toMul = toralVector p w.toMul + z := by
    change Lie.targetMapLinear p.inclusion k ξ + z + c • Lie.targetMapLinear p.inclusion k v =
      Lie.targetMapLinear p.inclusion k (ξ + c • v) + z
    rw [map_add, map_smul, add_right_comm]
  rw [hw]
  apply containment p (toral_mem p w) hz
  have hu : IsUnit (e k w.toMul (rootDiscriminant k p.rootDatum).val) := by
    rw [rootDiscriminant_val, map_prod]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => by
      rw [he k w.toMul]
      exact h i)
  intro a ha
  obtain ⟨t, ht, _⟩ := (hcent.fixed_iff (p := p) hc (he k w.toMul) hu a).mp ha
  exact SubgroupFunctor.mem_range.mpr ⟨t, ht⟩

private theorem transfer {H : GroupScheme (Spec (CommRingCat.of k))} (j : H ⟶ G)
    (q : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (φ : H ≅ principalBorel p)
    (hφ : j ≫ (G.innerIso q).hom = φ.hom ≫ principalBorelHom p)
    {W : Over (Spec (CommRingCat.of k))} (x : W ⟶ G.X) :
    x ∈ (SubgroupFunctor.range j).carrier W ↔
      x ≫ (G.innerIso q).hom.hom.hom ∈ (B).carrier W := by
  have he : j.hom.hom ≫ (G.innerIso q).hom.hom.hom =
      φ.hom.hom.hom ≫ (principalBorelHom p).hom.hom :=
    congrArg (fun f : H ⟶ G => f.hom.hom) hφ
  rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ φ.hom.hom.hom, by rw [Category.assoc, Category.assoc, he]⟩
  · rintro ⟨y, hy⟩
    have hi : φ.inv.hom.hom ≫ φ.hom.hom.hom = 𝟙 _ :=
      congrArg (fun f : principalBorel p ⟶ principalBorel p => f.hom.hom) φ.inv_hom_id
    let : IsIso (G.innerIso q).hom.hom.hom :=
      Functor.map_isIso (Grp.forget _) (G.innerIso q).hom
    refine ⟨y ≫ φ.inv.hom.hom, (cancel_mono (G.innerIso q).hom.hom.hom).mp ?_⟩
    rw [Category.assoc _ j.hom.hom, he, ← Category.assoc, Category.assoc y, hi,
      Category.comp_id, hy]

/-- Transfer the construction for the positive Borel to an arbitrary Borel. -/
theorem all_borels (hcent : ToralCentralizerStatement.{u}) :
    BorelLineStatement.{u} := by
  intro k _ _ G _ p hc H j hj X hX
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : ConnectedSpace G.X.left := p.isConnectedReductive.connectedSpace
  obtain ⟨q, φ, hφ⟩ := (borelConjugacy k G).2 H _ j (principalBorelHom p) hj
    (principalBorelIdentification k G p).1.1
  let a : Lie.AffinePoints G k := G.constantPoint q _
  have hm (x : Additive (lieKernel G k)) :
      x ∈ (SubgroupFunctor.range j).lie k ↔
        adjoint G k a x ∈ (SubgroupFunctor.range (principalBorelHom p)).lie k := by
    rw [show adjoint G k a x = Lie.targetMapLinear (G.innerIso q).hom k x from
      (Lie.targetMapLinear_innerIso G q k x).symm]
    exact transfer p j q φ hφ x.toMul.val
  obtain ⟨v, hv, hv'⟩ := principal p hcent hc _ ((hm X).mp hX)
  have hav : adjoint G k a (adjoint G k a⁻¹ v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  refine ⟨adjoint G k a⁻¹ v, (hm _).mpr (hav.symm ▸ hv), hv'.mono ?_⟩
  intro c h g hg
  apply (transfer p j q φ hφ g).mpr
  rw [G.comp_innerIso_hom]
  apply h
  have he : adjoint G k a (X + c • adjoint G k a⁻¹ v) = adjoint G k a X + c • v := by
    rw [map_add, map_smul, hav]
  rw [← he, ← Module.End.mul_apply, ← map_mul]
  change adjoint G k (a * g * a⁻¹ * a) _ = _
  rw [inv_mul_cancel_right, map_mul, Module.End.mul_apply, hg]

end BorelLine

/-- A line through any prescribed Borel Lie point has stabilizers in the Borel
away from finitely many parameters. -/
theorem borelLine : BorelLineStatement.{u} :=
  BorelLine.all_borels toralCentralizer

end Langlands.Ngo

#check Langlands.Ngo.borelLine
#print axioms Langlands.Ngo.borelLine
