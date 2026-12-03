import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductInputStatements
import Langlands.Covering.KazhdanPatterson.KPWeakEquivalencePowerRestriction
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Representation.Tensor.FiniteProperties

/-! # Recovery of the factors of the metaplectic tensor product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)
open Representation (IntertwiningMap)
open scoped DirectSum MonoidAlgebra

attribute [local instance] trivialCoefficientAction

universe u uF uA uV uG uM

private theorem nonzero_map_of_spanning_ranges
    {R X X' Y : Type*} [Ring R]
    [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
    [AddCommGroup Y] [Module R Y] [IsSemisimpleModule R X]
    (hspan : (⨆ f : X →ₗ[R] Y, LinearMap.range f) = ⊤)
    (f' : X' →ₗ[R] Y) (hf' : f' ≠ 0) :
    ∃ t : X' →ₗ[R] X, t ≠ 0 := by
  classical
  let I := X →ₗ[R] Y
  let q : (⨁ _ : I, X) →ₗ[R] Y := DirectSum.toModule R I Y (fun f => f)
  have hq : Function.Surjective q := LinearMap.range_eq_top.mp (top_unique (by
    rw [← hspan]
    apply iSup_le
    intro f
    rintro y ⟨x, rfl⟩
    exact ⟨DirectSum.lof R I (fun _ => X) f x, by simp [q]⟩))
  let : IsSemisimpleModule R (⨁ _ : I, X) :=
    inferInstanceAs (IsSemisimpleModule R (DFinsupp (fun _ : I => X)))
  obtain ⟨s, hs⟩ := IsSemisimpleModule.lifting_property q hq f'
  have hs0 : s ≠ 0 := by
    intro h
    apply hf'
    rw [← hs, h, LinearMap.comp_zero]
  obtain ⟨x, hx⟩ : ∃ x, s x ≠ 0 := by
    by_contra! h
    exact hs0 (LinearMap.ext h)
  obtain ⟨i, hi⟩ : ∃ i : I, s x i ≠ 0 := by
    by_contra! h
    exact hx (DFinsupp.ext h)
  refine ⟨(DirectSum.component R I (fun _ => X) i).comp s, ?_⟩
  intro h
  exact hi (LinearMap.congr_fun h x)

set_option maxHeartbeats 1000000 in
private theorem nonzero_restrictionIntertwiner_of_conjugation
    {G : Type uG} [Group G] {M : Type uM} [Group M]
    {V V' W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W] [Module ℂ W] (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (j : G →* M)
    (hconj : ∀ x : M, ∃ b : G, ∀ y : N, x * j y = j (b * y * b⁻¹) * x)
    (ρ : Representation ℂ G V) (ρ' : Representation ℂ G V') (τ : Representation ℂ M W)
    (hirr : ρ.IsIrreducible) (hτ : τ.IsIrreducible)
    (f : IntertwiningMap (ρ.comp N.subtype) (τ.comp (j.comp N.subtype))) (hf : f ≠ 0)
    (f' : IntertwiningMap (ρ'.comp N.subtype) (τ.comp (j.comp N.subtype))) (hf' : f' ≠ 0) :
    ∃ t : IntertwiningMap (ρ'.comp N.subtype) (ρ.comp N.subtype), t ≠ 0 := by
  let ρN := ρ.comp N.subtype
  let ρ'N := ρ'.comp N.subtype
  let τN := τ.comp (j.comp N.subtype)
  let X := Representation.asModule ρN
  let Y := Representation.asModule τN
  let S : Submodule ℂ[N] Y := ⨆ p : X →ₗ[ℂ[N]] Y, LinearMap.range p
  let : IsSemisimpleModule ℂ[N] X := FiniteIndexRestriction.isSemisimpleModule_asModule ρ N hirr
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (IntertwiningMap.ext (LinearMap.ext h))
  have horbit (x : M) : (Representation.asModuleEquiv τN).symm (τ x (f v)) ∈ S := by
    obtain ⟨b, hb⟩ := hconj x⁻¹
    let t : IntertwiningMap ρN τN :=
      { toLinearMap := (τ x).comp (f.toLinearMap.comp (ρ b))
        isIntertwining' := fun y => by
          apply LinearMap.ext
          intro w
          have hby : b * (y : G) * b⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance _ y.property b
          have ht := f.isIntertwining _ _ (⟨b * y * b⁻¹, hby⟩ : N) (ρ b w)
          change f (ρ (b * y * b⁻¹) (ρ b w)) =
            τ (j (b * y * b⁻¹)) (f (ρ b w)) at ht
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply] at ht
          have he : j y * x = x * j (b * y * b⁻¹) := by
            calc
              j y * x = x * (x⁻¹ * j y) * x := by group
              _ = x * j (b * y * b⁻¹) := by rw [hb y]; group
          change τ x (f (ρ b (ρ y w))) = τ (j y) (τ x (f (ρ b w)))
          rw [ht, ← Module.End.mul_apply, ← map_mul, ← he, map_mul, Module.End.mul_apply] }
    let p : X →ₗ[ℂ[N]] Y := IntertwiningMap.equivLinearMapAsModule _ _ t
    apply Submodule.mem_iSup_of_mem p
    refine ⟨(Representation.asModuleEquiv ρN).symm (ρ b⁻¹ v), ?_⟩
    change τ x (f (ρ b (ρ b⁻¹ v))) = τ x (f v)
    rw [Representation.self_inv_apply]
  have hmemS (w : W) : (Representation.asModuleEquiv τN).symm w ∈ S := by
    have hmem : w ∈ Submodule.span ℂ (Set.range fun x => τ x (f v)) := by
      rw [FiniteIndexRestriction.span_orbit_eq_top τ hτ hv]
      exact Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨x, rfl⟩ := hy
      exact horbit x
    | zero => rw [map_zero]; exact Submodule.zero_mem S
    | add _ _ _ _ hy hz => rw [map_add]; exact Submodule.add_mem S hy hz
    | smul a _ _ hy =>
      rw [Representation.asModuleEquiv_symm_map_smul]
      exact Submodule.smul_mem S (algebraMap ℂ ℂ[N] a) hy
  have hspan : S = ⊤ := top_unique fun w _ => hmemS (Representation.asModuleEquiv τN w)
  let e := IntertwiningMap.equivLinearMapAsModule ρ'N τN
  have hf'₀ : e f' ≠ 0 := fun h => hf' (e.injective (h.trans e.map_zero.symm))
  obtain ⟨l, hl⟩ := nonzero_map_of_spanning_ranges hspan (e f') hf'₀
  let E := IntertwiningMap.equivLinearMapAsModule ρ'N ρN
  exact ⟨E.symm l, fun h => hl (E.symm.injective (h.trans E.symm.map_zero.symm))⟩

section SingleBlock

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F)) (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)
  {π : ∀ i : Fin B.length,
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε}
  {ω : Subgroup.center σ.Extension →* ℂˣ}
  {τ : letI : TopologicalSpace σ.Extension := D.topology
    GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B σ) ε}

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A metaplectic tensor realization gives a nonzero restriction intertwiner on each
determinant-power block. -/
theorem IsGenuineMetaplecticTensorProduct.exists_blockIntertwiner
    (hτ : IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ)
    (i : Fin B.length) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
    ∃ f : IntertwiningMap ((π i).obj.representation.comp (powerFactorPreimage B e κ H c i).subtype)
      (τ.obj.representation.comp
        ((coveredLeviBlockInclusion B σ κ H c m i).comp (powerFactorPreimage B e κ H c i).subtype)),
      f ≠ 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : ∀ j, TopologicalSpace (powerFactorPreimage B e κ H c j) :=
    fun j => powerFactorPreimageTopology B e κ H c j (Dᵢ j)
  obtain ⟨_, _, f, v, hv⟩ := hτ
  let V := fun j => (blockPowerRestriction B e ε κ H c Dᵢ j).obj (π j)
  let W : Fin B.length → Type uV := fun j => (V j).obj
  let U := PiTensorProduct ℂ W
  let T := (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj
  let f₀ : U →ₗ[ℂ] τ.obj := (SmoothRep.hom f).toLinearMap
  let w : U := v
  have hw : f₀ w ≠ 0 := hv
  obtain ⟨t, ht⟩ : ∃ t : ∀ j, W j, f₀ (PiTensorProduct.tprod ℂ t) ≠ 0 := by
    by_contra! h
    apply hw
    induction w using PiTensorProduct.induction_on with
    | smul_tprod a x => rw [map_smul, h, smul_zero]
    | add x y hx hy => rw [map_add, hx, hy, zero_add]
  let ins : W i →ₗ[ℂ] U := (PiTensorProduct.tprod ℂ).toLinearMap t i
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let j := coveredLeviPowerEquiv B e σ
  let l := coveredLeviBlockInclusion B σ κ H c m i
  let blockAction (k : Fin B.length) :
      Representation ℂ (powerFactorPreimage B e κ H c k) (W k) := (V k).obj.representation
  let g : IntertwiningMap (blockAction i)
      (τ.obj.representation.comp (l.comp (powerFactorPreimage B e κ H c i).subtype)) :=
    { toLinearMap := f₀.comp ins
      isIntertwining' := fun x => by
        apply LinearMap.ext
        intro y
        have h := (SmoothRep.hom f).isIntertwining _ _ (j (p.projection (Pi.mulSingle i x))) (ins y)
        change f₀ (T.representation (j (p.projection (Pi.mulSingle i x))) (ins y)) =
          τ.obj.representation (j (p.projection (Pi.mulSingle i x))).val (f₀ (ins y)) at h
        rw [show T.representation (j (p.projection (Pi.mulSingle i x))) =
            FiniteTensor.external blockAction (Pi.mulSingle i x) from
            coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V _,
          FiniteTensor.external_mulSingle, coveredLeviPowerEquiv_projection_mulSingle] at h
        have hins : PiTensorProduct.map (FiniteTensor.slot i (blockAction i x)) (ins y) =
            ins (blockAction i x y) :=
          FiniteTensor.map_slot_tprod_update i (blockAction i x) t y
        change f₀ (ins (blockAction i x y)) = τ.obj.representation (l x.val) (f₀ (ins y))
        exact (congrArg (fun w : U => f₀ w) hins.symm).trans h }
  refine ⟨g, ?_⟩
  intro hg
  apply ht
  have h := congrArg (fun z : IntertwiningMap (blockAction i)
    (τ.obj.representation.comp (l.comp (powerFactorPreimage B e κ H c i).subtype)) => z (t i)) hg
  change f₀ (PiTensorProduct.tprod ℂ (Function.update t i (t i))) = 0 at h
  rwa [Function.update_eq_self] at h

end SingleBlock

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The factors of a metaplectic tensor product of irreducibles are determined up to weak
equivalence. -/
theorem kpMetaplecticTensorProductFactors : KPMetaplecticTensorProductFactorsStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB m m' π π' hirr hirr' ω ω' τ hτ hτ' i
  let : TopologicalSpace (G r).Extension := (D r).topology
  let : TopologicalSpace (G (B.size i)).Extension := (D (B.size i)).topology
  have hτ'₀ := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (G r) hn (D r) ε
    (fun j => K (B.size j)) H c m m' hA (fun j => D (B.size j)) hB π' ω' τ).mpr hτ'
  obtain ⟨f, hf⟩ := IsGenuineMetaplecticTensorProduct.exists_blockIntertwiner B n (G r) hn (D r) ε
    (fun j => K (B.size j)) H c m hA (fun j => D (B.size j)) hB hτ i
  obtain ⟨f', hf'⟩ := IsGenuineMetaplecticTensorProduct.exists_blockIntertwiner B n (G r) hn (D r) ε
    (fun j => K (B.size j)) H c m hA (fun j => D (B.size j)) hB hτ'₀ i
  let N := (determinantPowerSubgroup n (B.size i) F).comap (projection (G (B.size i)))
  let : N.Normal := inferInstanceAs (((determinantPowerSubgroup n (B.size i) F).comap
    (projection (G (B.size i)))).Normal)
  let : (determinantPowerSubgroup n (B.size i) F).FiniteIndex :=
    determinantPowerSubgroup_finiteIndex n hn (B.size i)
  let : N.FiniteIndex := inferInstanceAs (((determinantPowerSubgroup n (B.size i) F).comap
    (projection (G (B.size i)))).FiniteIndex)
  let j := coveredLeviBlockInclusion B (G r) (fun j => K (B.size j)) H c m i
  have hconj (x : leviPreimage B (G r)) : ∃ b : (G (B.size i)).Extension,
      ∀ y : N, x * j y = j (b * y * b⁻¹) * x := by
    obtain ⟨b, _, hb⟩ :=
      exists_conjugate_coveredLeviBlockInclusion B (G r) (fun j => K (B.size j)) H c m n hA i x
    exact ⟨b, hb⟩
  obtain ⟨g, hg⟩ := nonzero_restrictionIntertwiner_of_conjugation N j hconj
    (π i).obj.representation (π' i).obj.representation τ.obj.representation (hirr i) hτ.1 f hf f' hf'
  exact isKPWeaklyEquivalent_of_powerRestrictionIntertwining hn (inl (G (B.size i)))
    (projection (G (B.size i))) (D (B.size i)).continuous_projection (projection_inl (G (B.size i)))
    ε (π i) (π' i) (B.positive i) (projection_surjective (G (B.size i))) (hirr i) (hirr' i) g hg

end Langlands.KazhdanPatterson
