import Langlands.Covering.KazhdanPatterson.KPDeterminantPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.KPUniformTensorTransport
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Covering.KazhdanPatterson.GenuineMetaplecticTensorProduct
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Tensor.FiniteRegrouping

/-! # Block permutations of a uniform covered metaplectic tensor -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General CuspidalSupport Geometric
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

section Conjugation

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (g : σ.Extension)
  (hg : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ)

/-- Conjugate a genuine representation of a covered Levi by an element normalizing that Levi. -/
def kpGenuineLeviConjugate (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine ⟨(conjugationFunctor g hg).obj A.obj, ?_⟩
  intro a v
  have h : conjugationEquiv g hg (leviPreimageCoefficientInclusion B σ a) =
      leviPreimageCoefficientInclusion B σ a := by
    apply Subtype.ext
    change g⁻¹ * inl σ a * g = inl σ a
    rw [Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  change A.obj.representation (conjugationEquiv g hg (leviPreimageCoefficientInclusion B σ a)) v = _
  rw [h]
  exact A.property a v

end Conjugation

section Uniform

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {k d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (k * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (K : CentralTwoCocycle (GeneralLinear d F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform k d hd) (fun _ => K) H c)
    σ (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.uniform k d hd).leviEmbedding F))
  (hexp : ∀ a : rootsOfUnity n F, a ^ n = 1) (hk : 0 < k)

local notation "B" => BlockShape.uniform k d hd
local notation "κ" => fun _ : Fin k => K
local notation "C" => K.pointwiseMul (determinantTwist H c)
local notation "G₀" => determinantPowerPreimage C n
local notation "blockInclusion" => coveredLeviBlockInclusion B σ κ H c m

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem uniform_block_conjugation (e : Equiv.Perm (Fin k)) (i : Fin k)
    (x : GeneralLinear d F) :
    let t := permutation (k * d) F ((B).blockPermutation e)
    t⁻¹ * (B).leviEmbedding F (leviBlockInclusion B i x) * t =
      (B).leviEmbedding F (leviBlockInclusion B (e i) x) := by
  let h := conjugatesLevi_blockPermutation (F := F) B e
  let v : ((B).permute e).Levi F := leviBlockInclusion B i x
  change _ = (B).leviEmbedding F (leviBlockInclusion B (e i) x)
  refine (leviConjugation_symm_embedding B ((B).permute e) ((B).blockPermutation e) h v).symm.trans ?_
  apply congrArg ((B).leviEmbedding F)
  funext j
  obtain ⟨l, rfl⟩ := e.surjective j
  refine (leviConjugation_symm_blockPermutation_apply B e h v l).trans ?_
  change (Pi.mulSingle i x : Fin k → GeneralLinear d F) l = (Pi.mulSingle (e i) x : Fin k → GeneralLinear d F) (e l)
  by_cases hli : l = i
  · subst l
    simp
  · rw [Pi.mulSingle_eq_of_ne hli, Pi.mulSingle_eq_of_ne (e.injective.ne hli)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coveredLeviBlockInclusion_inl (i : Fin k) (a : rootsOfUnity n F) :
    (blockInclusion i (inl C a) : σ.Extension) = inl σ a := by
  change m.toMonoidHom (twistedBlockInclusion B κ H c i (inl C a)) = _
  have h : twistedBlockInclusion B κ H c i (inl C a) = inl (blockLeviCocycle B κ H c) a := by
    apply NormalizedTwoCocycle.Extension.ext
    · rfl
    · exact map_one (leviBlockInclusion B i)
  rw [h]
  exact m.toMonoidHom_inl a

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hn hexp in
set_option maxHeartbeats 1500000 in
/-- A lift of the uniform block permutation conjugates each block's determinant-power cover
onto the corresponding block via its unchanged matrix coordinates. -/
theorem kpUniformBlockInclusion_conjugation (e : Equiv.Perm (Fin k)) (g : σ.Extension)
    (hg : projection σ g = permutation (k * d) F ((B).blockPermutation e))
    (i : Fin k) (x : G₀) :
    g⁻¹ * (blockInclusion i x.val : σ.Extension) * g =
      (blockInclusion (e i) x.val : σ.Extension) := by
  let f := (MulAut.conj g).symm.toMonoidHom.comp ((leviPreimage B σ).subtype.comp (blockInclusion i))
  let f' := (leviPreimage B σ).subtype.comp (blockInclusion (e i))
  have hproj (y : (C).Extension) : projection σ (f y) = projection σ (f' y) := by
    change projection σ (g⁻¹ * (blockInclusion i y : σ.Extension) * g) = _
    rw [map_mul, map_mul, map_inv, hg]
    exact uniform_block_conjugation hd e i (projection C y)
  have hcoeff (a : rootsOfUnity n F) : f (inl C a) = f' (inl C a) := by
    change g⁻¹ * (blockInclusion i (inl C a) : σ.Extension) * g =
      (blockInclusion (e i) (inl C a) : σ.Extension)
    have hi := coveredLeviBlockInclusion_inl hd σ K H c m i a
    have he := coveredLeviBlockInclusion_inl hd σ K H c m (e i) a
    calc
      _ = g⁻¹ * inl σ a * g := congrArg (fun z : σ.Extension => g⁻¹ * z * g) hi
      _ = inl σ a := by
        rw [Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      _ = _ := he.symm
  exact coverHom_eq_on_determinantPowerPreimage hd hn hexp C σ f f' hproj hcoeff x.property

variable (D₀ : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))

local notation "P" => localAmbientPowerPresentation B n κ H c σ m hexp hk
local notation "Λ" => coveredLeviPowerSubgroup B n σ
local notation "π" => coveredLeviPowerEquiv B n σ

private def powerTupleToLevi : (Fin k → G₀) →* leviPreimage B σ :=
  (Λ).subtype.comp ((π).toMonoidHom.comp (P).projection)

include hn in
set_option maxHeartbeats 1000000 in
private theorem powerTupleToLevi_conj (e : Equiv.Perm (Fin k)) (g : σ.Extension)
    (hg : projection σ g = permutation (k * d) F ((B).blockPermutation e)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (h : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ)
      (x : Fin k → G₀),
      conjugationEquiv g h (powerTupleToLevi hd σ K H c m hexp hk x) =
        powerTupleToLevi hd σ K H c m hexp hk ((FiniteTensor.reindexGroup (fun _ : Fin k => G₀) e).symm x) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro h x
  let q := powerTupleToLevi hd σ K H c m hexp hk
  let a := (conjugationEquiv g h).toMonoidHom.comp q
  let b := q.comp (FiniteTensor.reindexGroup (fun _ : Fin k => G₀) e).symm.toMonoidHom
  suffices hh : a = b from DFunLike.congr_fun hh x
  apply MonoidHom.pi_ext
  intro i y
  have hperm : (FiniteTensor.reindexGroup (fun _ : Fin k => G₀) e).symm (Pi.mulSingle i y) =
      Pi.mulSingle (e i) y := by
    funext j
    obtain ⟨l, rfl⟩ := e.surjective j
    rw [FiniteTensor.reindexGroup_symm_apply_image]
    by_cases hli : l = i
    · subst l
      simp
    · rw [Pi.mulSingle_eq_of_ne hli, Pi.mulSingle_eq_of_ne (e.injective.ne hli)]
  apply Subtype.ext
  change g⁻¹ * (q (Pi.mulSingle i y) : σ.Extension) * g =
    (q ((FiniteTensor.reindexGroup (fun _ : Fin k => G₀) e).symm (Pi.mulSingle i y)) : σ.Extension)
  rw [hperm]
  have hslot (j : Fin k) : q (Pi.mulSingle j y) = blockInclusion j y.val :=
    coveredLeviPowerEquiv_projection_mulSingle B σ κ H c m n hexp hk j y
  rw [hslot i, hslot (e i)]
  exact kpUniformBlockInclusion_conjugation hd σ hn K H c m hexp e g hg i y

local notation "Tensor" => coveredLeviBlockPowerTensor B n σ hn D ε κ H c m hexp (fun _ => D₀) hk
local notation "IsProduct" => IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hexp (fun _ => D₀) hk

set_option maxHeartbeats 2500000 in
/-- Transporting a uniform metaplectic tensor along the lifted block permutation permutes its
factors and preserves its ambient central character. -/
theorem IsGenuineMetaplecticTensorProduct.uniform_permutation
    (πᵢ : Fin k → KPGenuineSmoothRep.{u, u} C D₀.topology ε)
    (ω : Subgroup.center σ.Extension →* ℂˣ)
    (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) (hA : IsProduct πᵢ ω A)
    (e : Equiv.Perm (Fin k)) (g : σ.Extension)
    (hg : projection σ g = permutation (k * d) F ((B).blockPermutation e))
    (h : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ) :
    IsProduct (fun i => πᵢ (e i)) ω (kpGenuineLeviConjugate B σ D ε g h A) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : TopologicalSpace (C).Extension := D₀.topology
  let A' := kpGenuineLeviConjugate B σ D ε g h A
  obtain ⟨hirr, hcenter, f, x, hx⟩ := hA
  have hA' : A'.obj.IsIrreducible :=
    (isIrreducible_conjugationFunctor_obj_iff g h A.obj).mpr hirr
  have hcenter' (z : Subgroup.center σ.Extension) (v : A'.obj) :
      A'.obj.representation ⟨z.val, center_le_leviPreimage B σ z.property⟩ v = (ω z : ℂ) • v := by
    have hz : conjugationEquiv g h ⟨z.val, center_le_leviPreimage B σ z.property⟩ =
        (⟨z.val, center_le_leviPreimage B σ z.property⟩ : leviPreimage B σ) := by
      apply Subtype.ext
      change g⁻¹ * z.val * g = z.val
      rw [Subgroup.mem_center_iff.mp z.property g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    change A.obj.representation (conjugationEquiv g h _) v = _
    rw [hz]
    exact hcenter z v
  let : ∀ i : Fin k, TopologicalSpace (powerFactorPreimage B n κ H c i) :=
    fun i => powerFactorPreimageTopology B n κ H c i D₀
  let V (i : Fin k) : GenuineSmoothRep.{u, u, u} (powerFactorCoefficientInclusion B n κ H c i) ε :=
    (blockPowerRestriction B n ε κ H c (fun _ => D₀) i).obj (πᵢ i)
  let ρ (i : Fin k) : Representation ℂ G₀ (V i).obj := (V i).obj.representation
  let E := FiniteTensor.reindexEquiv e ρ
  let q := powerTupleToLevi hd σ K H c m hexp hk
  let f' : (Tensor (fun i => πᵢ (e i))).obj.representation.IntertwiningMap
      ((coveredLeviPowerRestriction B n σ D ε).obj A').obj.representation :=
    { toLinearMap := (SmoothRep.hom f).toLinearMap ∘ₗ E.symm.toLinearEquiv.toLinearMap
      isIntertwining' := fun a => by
        obtain ⟨y, hy⟩ := (P).surjective ((π).symm a)
        have ha : π ((P).projection y) = a := (congrArg π hy).trans ((π).apply_symm_apply a)
        subst a
        let y' := (FiniteTensor.reindexGroup (fun _ : Fin k => G₀) e).symm y
        have hq : conjugationEquiv g h (q y) = q y' :=
          powerTupleToLevi_conj hd σ D hn K H c m hexp hk e g hg h y
        apply LinearMap.ext
        intro v
        change SmoothRep.hom f (E.symm ((Tensor (fun i => πᵢ (e i))).obj.representation
          (π ((P).projection y)) v)) =
          A.obj.representation (conjugationEquiv g h (q y)) (SmoothRep.hom f (E.symm v))
        have hV := coveredLeviPowerTensor_projection B n σ hn D ε κ H c m hexp
          (fun _ => D₀) hk V y'
        have hVe := coveredLeviPowerTensor_projection B n σ hn D ε κ H c m hexp
          (fun _ => D₀) hk (fun i => V (e i)) y
        have hE : E.symm (FiniteTensor.external (fun j => ρ (e j)) y v) =
            FiniteTensor.external ρ y' (E.symm v) := E.symm.isIntertwining _ _ y v
        have h₃ : SmoothRep.hom f (E.symm ((Tensor (fun i => πᵢ (e i))).obj.representation
              (π ((P).projection y)) v)) =
            SmoothRep.hom f ((Tensor πᵢ).obj.representation (π ((P).projection y')) (E.symm v)) :=
          calc
            SmoothRep.hom f (E.symm ((Tensor (fun i => πᵢ (e i))).obj.representation
                (π ((P).projection y)) v)) =
                  SmoothRep.hom f (E.symm (FiniteTensor.external (fun j => ρ (e j)) y v)) :=
              congrArg (fun T => SmoothRep.hom f (E.symm (T v))) hVe
            _ = SmoothRep.hom f (FiniteTensor.external ρ y' (E.symm v)) :=
              congrArg (SmoothRep.hom f) hE
            _ = SmoothRep.hom f
                  ((Tensor πᵢ).obj.representation (π ((P).projection y')) (E.symm v)) :=
              congrArg (fun T => SmoothRep.hom f (T (E.symm v))) hV.symm
        have h₄ : A.obj.representation (q y') (SmoothRep.hom f (E.symm v)) =
            A.obj.representation (conjugationEquiv g h (q y)) (SmoothRep.hom f (E.symm v)) :=
          congrArg (fun z : leviPreimage B σ =>
            A.obj.representation z (SmoothRep.hom f (E.symm v))) hq.symm
        refine h₃.trans (Eq.trans ?_ h₄)
        exact (SmoothRep.hom f).isIntertwining _ _ (π ((P).projection y')) (E.symm v) }
  refine ⟨hA', hcenter', SmoothRep.ofHom f', E x, ?_⟩
  change SmoothRep.hom f (E.symm (E x)) ≠ 0
  have hEx : E.symm (E x) = x := E.toLinearEquiv.symm_apply_apply x
  exact fun hz => hx ((congrArg (SmoothRep.hom f) hEx).symm.trans hz)

end Uniform

end Langlands.KazhdanPatterson
