import Langlands.Covering.KazhdanPatterson.KPIrreducibilityCriterionProof
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductProof
import Langlands.Covering.KazhdanPatterson.KPDeterminantPowerLiftComparison
import Langlands.Covering.KazhdanPatterson.CoveredLeviIndividualBlock
import Langlands.Covering.KazhdanPatterson.KPReversedInductionQuotient
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Representation.Tensor.FiniteRegrouping
import Langlands.Representation.Geometric.CoarseLeviReversal
import Langlands.Representation.CuspidalSupport.AssociationReduction

/-! # Proof of the irreducibility criterion of Kaplan, Lapid and Zou, Corollary 5.5

Conjugation by a lift `g` of the block reversal matrix carries each block of the reversed shape
onto the reversed block of the original shape, on the covers of the blocks and on their
determinant-power subgroups. It therefore carries a metaplectic tensor product of the reversed
family `(σₖ, …, σ₁)` on the reversed shape to a metaplectic tensor product of `(σ₁, …, σₖ)` on
the original shape with the same central character (Kaplan, Lapid and Zou, (5.2)). By
uniqueness of metaplectic tensor products this conjugate is isomorphic to `τ`, so the
normalized induction of `τ'` along the reversed shape is isomorphic to the normalized induction
of `τ` along the opposite parabolic, and Lemma 5.4 (`kpIrreducibilityCriterion`) applies. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open OppositeCuspidalJacquetFiltration (leviReverseEquiv reverseMatrix_mul_leviEmbedding)
open NormalizedTwoCocycle.Extension (inl projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u uF uA uG uV

section Reindex

variable {I : Type*} {J : Type*} [DecidableEq I] [DecidableEq J] (H : I → Type uG)
  [∀ i, Group (H i)] (e : J ≃ I)

/-- Reindexing a product of groups backwards sends the tuple supported at one index to the
tuple supported at its image. -/
theorem reindexGroup_symm_mulSingle (j : J) (y : H (e j)) :
    (FiniteTensor.reindexGroup H e).symm (Pi.mulSingle (M := fun j => H (e j)) j y) =
      Pi.mulSingle (M := H) (e j) y := by
  funext i
  obtain ⟨k, rfl⟩ := e.surjective i
  rw [FiniteTensor.reindexGroup_symm_apply_image]
  by_cases hk : k = j
  · subst hk
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne (e.injective.ne hk)]

end Reindex

section Reversal

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- Block reversal conjugates the inclusion of the `j`-th block of the reversed shape onto
the inclusion of the reversed block of the original shape. -/
theorem reverseMatrix_conj_leviBlockInclusion (j : Fin B.length)
    (y : GeneralLinear (B.size j.rev) F) :
    B.reverseMatrix F * B.reverse.leviEmbedding F (leviBlockInclusion B.reverse j y) *
        (B.reverseMatrix F)⁻¹ =
      B.leviEmbedding F (leviBlockInclusion B j.rev y) := by
  have h : leviReverseEquiv B (leviBlockInclusion B j.rev y) =
      leviBlockInclusion B.reverse j y := by
    funext i
    change (Pi.mulSingle (M := fun k => GeneralLinear (B.size k) F) j.rev y) i.rev =
      (Pi.mulSingle (M := fun k => GeneralLinear (B.reverse.size k) F) j y) i
    by_cases hi : i = j
    · subst hi
      exact (Pi.mulSingle_eq_same (M := fun k : Fin B.length => GeneralLinear (B.size k) F)
        i.rev y).trans (Pi.mulSingle_eq_same
          (M := fun k : Fin B.reverse.length => GeneralLinear (B.reverse.size k) F) i y).symm
    · exact (Pi.mulSingle_eq_of_ne (M := fun k : Fin B.length => GeneralLinear (B.size k) F)
        (Fin.rev_injective.ne hi) y).trans (Pi.mulSingle_eq_of_ne
          (M := fun k : Fin B.reverse.length => GeneralLinear (B.reverse.size k) F) hi y).symm
  rw [← h]
  exact reverseMatrix_mul_leviEmbedding B _

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id A)
    (B.leviEmbedding F))
  (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B.reverse (fun j => κ j.rev) H c) σ
    (MonoidHom.id A) (B.reverse.leviEmbedding F))

/-- The inclusion of a block cover into the covered Levi is the identity on coefficients. -/
theorem coveredLeviBlockInclusion_inl (i : Fin B.length) (a : A) :
    (coveredLeviBlockInclusion B σ κ H c m i (inl _ a)).val = inl σ a := by
  change m.toMonoidHom (twistedBlockInclusion B κ H c i (inl _ a)) = _
  have h : twistedBlockInclusion B κ H c i (inl _ a) = inl _ a :=
    NormalizedTwoCocycle.Extension.ext rfl (map_one _)
  rw [h, NormalizedTwoCocycle.MapData.toMonoidHom_inl, MonoidHom.id_apply]

set_option maxHeartbeats 1000000 in
/-- On each determinant-power factor, conjugation by the inverse of a lift of the block
reversal carries the inclusion of a block of the original shape onto the inclusion of the
same block cover as a block of the reversed shape. -/
theorem reverseLift_conj_coveredLeviBlockInclusion (e : ℕ) (he : (e : F) ≠ 0)
    (hexp : ∀ a : A, a ^ e = 1) {g : σ.Extension} (hg : projection σ g = B.reverseMatrix F)
    (j : Fin B.length) (x : powerFactorPreimage B e κ H c j.rev) :
    g⁻¹ * (coveredLeviBlockInclusion B σ κ H c m j.rev x.val).val * g =
      (coveredLeviBlockInclusion B.reverse σ (fun j => κ j.rev) H c m' j x.val).val := by
  let γ := twistedBlockCocycle B κ H c j.rev
  let f : γ.Extension →* σ.Extension := (MulAut.conj g⁻¹).toMonoidHom.comp
    ((leviPreimage B σ).subtype.comp (coveredLeviBlockInclusion B σ κ H c m j.rev))
  let f' : γ.Extension →* σ.Extension := (leviPreimage B.reverse σ).subtype.comp
    (coveredLeviBlockInclusion B.reverse σ (fun j => κ j.rev) H c m' j)
  have hproj (y : γ.Extension) : projection σ (f y) = projection σ (f' y) := by
    change projection σ (g⁻¹ * (coveredLeviBlockInclusion B σ κ H c m j.rev y).val * g⁻¹⁻¹) =
      B.reverse.leviEmbedding F (leviBlockInclusion B.reverse j y.right)
    have hmid : projection σ (coveredLeviBlockInclusion B σ κ H c m j.rev y).val =
        B.leviEmbedding F (leviBlockInclusion B j.rev y.right) := rfl
    rw [map_mul, map_mul, map_inv, inv_inv, hg, hmid,
      ← reverseMatrix_conj_leviBlockInclusion B j y.right]
    group
  have hcoeff (a : A) : f (inl γ a) = f' (inl γ a) := by
    change g⁻¹ * (coveredLeviBlockInclusion B σ κ H c m j.rev (inl γ a)).val * g⁻¹⁻¹ =
      (coveredLeviBlockInclusion B.reverse σ (fun j => κ j.rev) H c m' j (inl γ a)).val
    rw [coveredLeviBlockInclusion_inl, inv_inv,
      Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    exact (coveredLeviBlockInclusion_inl B.reverse σ (fun j => κ j.rev) H c m' j a).symm
  have h := coverHom_eq_on_determinantPowerPreimage (B.positive j.rev) he hexp γ σ f f'
    hproj hcoeff x.property
  change g⁻¹ * (coveredLeviBlockInclusion B σ κ H c m j.rev x.val).val * g⁻¹⁻¹ = _ at h
  rwa [inv_inv] at h

set_option maxHeartbeats 1000000 in
/-- On the determinant-power product presentations, conjugation by the inverse of a lift of
the block reversal carries the image of a reindexed tuple for the original shape to the image
of the tuple for the reversed shape. -/
theorem reverseLift_conj_powerProjection (e : ℕ) (he : (e : F) ≠ 0)
    (hexp : ∀ a : A, a ^ e = 1) (hB : 0 < B.length) {g : σ.Extension}
    (hg : projection σ g = B.reverseMatrix F)
    (x : ∀ j, powerFactorPreimage B.reverse e (fun j => κ j.rev) H c j) :
    g⁻¹ * (coveredLeviPowerEquiv B e σ
        ((localAmbientPowerPresentation B e κ H c σ m hexp hB).projection
          ((FiniteTensor.reindexGroup (fun i => ↥(powerFactorPreimage B e κ H c i))
            Fin.revPerm).symm x))).val.val * g =
      (coveredLeviPowerEquiv B.reverse e σ
        ((localAmbientPowerPresentation B.reverse e (fun j => κ j.rev) H c σ m' hexp hB).projection
          x)).val.val := by
  let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
  let p' := localAmbientPowerPresentation B.reverse e (fun j => κ j.rev) H c σ m' hexp hB
  let rev := FiniteTensor.reindexGroup (fun i => ↥(powerFactorPreimage B e κ H c i)) Fin.revPerm
  let ι := (leviPreimage B σ).subtype.comp
    ((coveredLeviPowerSubgroup B e σ).subtype.comp
      ((coveredLeviPowerEquiv B e σ).toMonoidHom.comp p.projection))
  let ι' := (leviPreimage B.reverse σ).subtype.comp
    ((coveredLeviPowerSubgroup B.reverse e σ).subtype.comp
      ((coveredLeviPowerEquiv B.reverse e σ).toMonoidHom.comp p'.projection))
  have h : (MulAut.conj g⁻¹).toMonoidHom.comp (ι.comp rev.symm.toMonoidHom) = ι' := by
    apply MonoidHom.pi_ext
    intro j y
    change g⁻¹ * (coveredLeviPowerEquiv B e σ (p.projection (rev.symm (Pi.mulSingle j y)))).val.val *
        g⁻¹⁻¹ = (coveredLeviPowerEquiv B.reverse e σ (p'.projection (Pi.mulSingle j y))).val.val
    rw [reindexGroup_symm_mulSingle, inv_inv]
    erw [coveredLeviPowerEquiv_projection_mulSingle B σ κ H c m e hexp hB,
      coveredLeviPowerEquiv_projection_mulSingle B.reverse σ (fun j => κ j.rev) H c m' e hexp hB]
    exact reverseLift_conj_coveredLeviBlockInclusion B σ κ H c m m' e he hexp hg j y
  have hx := DFunLike.congr_fun h x
  change g⁻¹ * (coveredLeviPowerEquiv B e σ (p.projection (rev.symm x))).val.val * g⁻¹⁻¹ = _ at hx
  rwa [inv_inv] at hx

end Reversal

section Transport

open Aubert.General (conjugationEquiv)

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (he : (e : F) ≠ 0) (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id A)
    (B.leviEmbedding F))
  (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B.reverse (fun j => κ j.rev) H c) σ
    (MonoidHom.id A) (B.reverse.leviEmbedding F))
  (hexp : ∀ a : A, a ^ e = 1)
  (Dᵢ : ∀ i : Fin B.length, LocalSplitData (projection (twistedBlockCocycle B κ H c i)))
  (hB : 0 < B.length)

/-- Conjugation by an element of the cover fixes the central coefficients. -/
theorem conjugationEquiv_comp_leviPreimageCoefficientInclusion {g : σ.Extension}
    (hgM : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B.reverse σ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    (conjugationEquiv g hgM).toMonoidHom.comp (leviPreimageCoefficientInclusion B σ) =
      leviPreimageCoefficientInclusion B.reverse σ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  refine MonoidHom.ext fun a => Subtype.ext ?_
  change g⁻¹ * inl σ a * g = inl σ a
  rw [Subgroup.mem_center_iff.mp (σ.inl_mem_center a) g⁻¹, mul_assoc, inv_mul_cancel, mul_one]

set_option maxHeartbeats 2000000 in
/-- Conjugation by a lift of the block reversal carries a metaplectic tensor product of the
reversed family `(π k, …, π 1)` on the reversed shape to a metaplectic tensor product of
`(π 1, …, π k)` on the original shape, with the same central character. -/
theorem isGenuineMetaplecticTensorProduct_reverseConjugate
    (π : ∀ i : Fin B.length,
      letI : TopologicalSpace (twistedBlockCocycle B κ H c i).Extension := (Dᵢ i).topology
      GenuineSmoothRep.{uA, max uF uA, uV} (inl (twistedBlockCocycle B κ H c i)) ε)
    (ω : Subgroup.center σ.Extension →* ℂˣ) {g : σ.Extension}
    (hg : projection σ g = B.reverseMatrix F)
    (hgM : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B.reverse σ)
    (τ' : letI : TopologicalSpace σ.Extension := D.topology
      GenuineSmoothRep.{uA, max uF uA, uV} (leviPreimageCoefficientInclusion B.reverse σ) ε)
    (hτ' : IsGenuineMetaplecticTensorProduct B.reverse e σ he D ε (fun j => κ j.rev) H c m' hexp
      (fun j => Dᵢ j.rev) hB (fun j => π j.rev) ω τ') :
    letI := D.topology
    letI := D.isTopologicalGroup
    IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω
      ((GenuineSmoothRep.pullbackFunctor (leviPreimageCoefficientInclusion B.reverse σ) ε
        (conjugationEquiv g hgM) (leviPreimageCoefficientInclusion B σ)
        (conjugationEquiv_comp_leviPreimageCoefficientInclusion B σ D hgM)).obj τ') := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let C := conjugationEquiv g hgM
  obtain ⟨hirr, hcenter, f', z', hz'⟩ := hτ'
  refine ⟨?_, ?_, ?_⟩
  · exact (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ'.obj.representation
      C.toMulEquiv).mpr hirr
  · intro a v
    have hb : C ⟨a.val, center_le_leviPreimage B σ a.property⟩ =
        ⟨a.val, center_le_leviPreimage B.reverse σ a.property⟩ := by
      apply Subtype.ext
      change g⁻¹ * a.val * g = a.val
      rw [Subgroup.mem_center_iff.mp a.property g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    change τ'.obj.representation (C ⟨a.val, center_le_leviPreimage B σ a.property⟩) v =
      (ω a : ℂ) • v
    rw [hb]
    exact hcenter a v
  · let P := fun i : Fin B.length => powerFactorPreimage B e κ H c i
    let : ∀ i : Fin B.length, TopologicalSpace (P i) :=
      fun i => powerFactorPreimageTopology B e κ H c i (Dᵢ i)
    let V := fun i => (blockPowerRestriction B e ε κ H c Dᵢ i).obj (π i)
    let V' := fun j : Fin B.reverse.length =>
      (blockPowerRestriction B.reverse e ε (fun j => κ j.rev) H c (fun j => Dᵢ j.rev) j).obj
        (π j.rev)
    let Y := (coveredLeviPowerTensor B e σ he D ε κ H c m hexp Dᵢ hB V).obj
    let Y' := (coveredLeviPowerTensor B.reverse e σ he D ε (fun j => κ j.rev) H c m' hexp
      (fun j => Dᵢ j.rev) hB V').obj
    let E : Y ≃ₗ[ℂ] Y' :=
      (FiniteTensor.reindexEquiv Fin.revPerm (fun i => (V i).obj.representation)).toLinearEquiv
    let p := localAmbientPowerPresentation B e κ H c σ m hexp hB
    let p' := localAmbientPowerPresentation B.reverse e (fun j => κ j.rev) H c σ m' hexp hB
    let rev := FiniteTensor.reindexGroup (fun i => ↥(powerFactorPreimage B e κ H c i)) Fin.revPerm
    let q := coveredLeviPowerEquiv B e σ
    let q' := coveredLeviPowerEquiv B.reverse e σ
    let X := (GenuineSmoothRep.pullbackFunctor (leviPreimageCoefficientInclusion B.reverse σ) ε
      C (leviPreimageCoefficientInclusion B σ)
      (conjugationEquiv_comp_leviPreimageCoefficientInclusion B σ D hgM)).obj τ'
    let S := coveredLeviPowerRestriction B e σ D ε
    let S' := coveredLeviPowerRestriction B.reverse e σ D ε
    let f₀ : Y' ⟶ (S'.obj τ').obj := f'
    have hact (x : ∀ j, powerFactorPreimage B.reverse e (fun j => κ j.rev) H c j) (y : Y) :
        E (Y.representation (q (p.projection (rev.symm x))) y) =
          Y'.representation (q' (p'.projection x)) (E y) := by
      have h1 := coveredLeviPowerTensor_projection B e σ he D ε κ H c m hexp Dᵢ hB V
        (rev.symm x)
      have h2 := coveredLeviPowerTensor_projection B.reverse e σ he D ε (fun j => κ j.rev) H c
        m' hexp (fun j => Dᵢ j.rev) hB V' x
      change Y.representation (q (p.projection (rev.symm x))) = _ at h1
      change Y'.representation (q' (p'.projection x)) = _ at h2
      rw [h1, h2]
      exact FiniteTensor.reindexEquiv_apply_action Fin.revPerm
        (fun i => (V i).obj.representation) x y
    have hIntertw (a : coveredLeviPowerSubgroup B e σ) (y : Y) :
        SmoothRep.hom f₀ (E (Y.representation a y)) =
          (S.obj X).obj.representation a (SmoothRep.hom f₀ (E y)) := by
      obtain ⟨b, rfl⟩ := (q.surjective.comp p.surjective) a
      obtain ⟨x, rfl⟩ := rev.symm.surjective b
      change SmoothRep.hom f₀ (E (Y.representation (q (p.projection (rev.symm x))) y)) =
        τ'.obj.representation (C (q (p.projection (rev.symm x))).val) (SmoothRep.hom f₀ (E y))
      have hgroup : C (q (p.projection (rev.symm x))).val = (q' (p'.projection x)).val :=
        Subtype.ext (reverseLift_conj_powerProjection B σ κ H c m m' e he hexp hB hg x)
      rw [hact x y]
      refine ((SmoothRep.hom f₀).isIntertwining _ _ (q' (p'.projection x)) (E y)).trans ?_
      exact congrArg (fun b : leviPreimage B.reverse σ =>
        τ'.obj.representation b (SmoothRep.hom f₀ (E y))) hgroup.symm
    let f : Y.representation.IntertwiningMap (S.obj X).obj.representation :=
      { toLinearMap := (SmoothRep.hom f₀).toLinearMap.comp E.toLinearMap
        isIntertwining' := fun a => LinearMap.ext (hIntertw a) }
    let z : Y' := z'
    refine ⟨SmoothRep.ofHom f, E.symm z, ?_⟩
    change SmoothRep.hom f₀ (E (E.symm z)) ≠ 0
    rw [LinearEquiv.apply_symm_apply]
    exact hz'

end Transport

open Aubert.General in
set_option maxHeartbeats 4000000 in
/-- Kaplan, Lapid and Zou, Corollary 5.5. Conjugation by a lift of the block reversal turns
the reversed metaplectic tensor product `τ'` into a metaplectic tensor product of the original
blocks, which is isomorphic to `τ` by uniqueness. Hence the normalized induction of `τ'` along
the reversed shape is isomorphic to the normalized induction of `τ` along the opposite
parabolic, and Lemma 5.4 applies. -/
theorem kpProductIrreducibilityCriterion : KPProductIrreducibilityCriterionStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB σs hσs m m' ω τ τ' hτ hτ' π P P'
    hπnt hπfin hsub hquot hmult
  let σ := G r
  let : TopologicalSpace σ.Extension := (D r).topology
  let : IsTopologicalGroup σ.Extension := (D r).isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := (D r).locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := (D r).nonarchimedeanGroup
  let κ := fun i : Fin B.length => K (B.size i)
  obtain ⟨g, hg⟩ := projection_surjective σ (B.reverseMatrix F)
  have hgM (x : σ.Extension) :
      x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B.reverse σ := by
    rw [kpReverseLevi_mem_iff B σ g hg (g⁻¹ * x * g)]
    have hx : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [hx]
  let X := (GenuineSmoothRep.pullbackFunctor (leviPreimageCoefficientInclusion B.reverse σ) ε
    (conjugationEquiv g hgM) (leviPreimageCoefficientInclusion B σ)
    (conjugationEquiv_comp_leviPreimageCoefficientInclusion B σ (D r) hgM)).obj τ'
  have hX : IsGenuineMetaplecticTensorProduct B n σ hn (D r) ε κ H c m hA
      (fun i => D (B.size i)) hB σs ω X :=
    isGenuineMetaplecticTensorProduct_reverseConjugate B n σ hn (D r) ε κ H c m m' hA
      (fun i => D (B.size i)) hB σs ω hg hgM τ' hτ'
  have hU' := kpMetaplecticTensorProduct F n hζ hn hA H hH c B hB (hc r) (ψ r)
    (fun i => hc (B.size i)) (fun i => ψ (B.size i)) (hψ r) (fun i => hψ (B.size i))
  let Uniq (σ' : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) : Prop :=
    ∀ (mσ : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ'
        (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
      (Dσ : LocalSplitData (projection σ')) (ωσ : Subgroup.center σ'.Extension →* ℂˣ),
      letI : TopologicalSpace σ'.Extension := Dσ.topology
      ∀ Y Z : KPGenuineLeviSmoothRep.{u, u} σ' Dσ.topology ε B,
        IsGenuineMetaplecticTensorProduct B n σ' hn Dσ ε κ H c mσ hA
          (fun i => D (B.size i)) hB σs ωσ Y →
        IsGenuineMetaplecticTensorProduct B n σ' hn Dσ ε κ H c mσ hA
          (fun i => D (B.size i)) hB σs ωσ Z →
        Nonempty (Y ≅ Z)
  have huniq : Uniq (steinbergKPCocycle (hc r) (ψ r) n hn hA H c) := by
    intro mσ Dσ ωσ
    exact (hU' mσ Dσ (fun i => D (B.size i)) ε σs hσs ωσ).2
  obtain ⟨eτ⟩ := (congrArg Uniq
    (steinbergKPCocycle_eq_twist_zero (hc r) (ψ r) hn hA H c)).mp huniq m (D r) ω τ X hτ hX
  let T := kpOppositeParabolicTriple σ (D r) hn B
  let R := kpParabolicTriple σ (D r) hn B.reverse
  have hgM' : ∀ x : σ.Extension, x ∈ T.M ↔ g⁻¹ * x * g ∈ R.M := hgM
  have hgU : ∀ x : σ.Extension, x ∈ T.U ↔ g⁻¹ * x * g ∈ R.U := by
    intro x
    rw [kpRadical_reversal_conjugation σ (D r) hn B g hg (g⁻¹ * x * g)]
    have hx : g⁻¹⁻¹ * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [hx]
  let eA : τ.obj ≅ (conjugationFunctor g hgM').obj τ'.obj := (ObjectProperty.ι _).mapIso eτ
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups R.U R.closed_U
    (kpParabolic_radical_isLimitOfCompactSubgroups σ (D r) hn B.reverse)
  let eUpper := (ClosedSemidirect.trivialRadicalCharacter R).normalizedInductionIso
    R.isSemidirectDecomposition rfl hδ τ'.obj
  let eConj := inductionConjugationIsoApp R.isSemidirectDecomposition T.isSemidirectDecomposition
    g (kpReverse_conj_mem_oppositeParabolic_iff σ (D r) hn B g hg) hgM' hgU R.closed_U T.closed_U
    τ'.obj
  let I := normalizedInductionFunctor.{u, u} T.isSemidirectDecomposition T.closed_U
  let e : P'.obj ≅ I.obj τ.obj := eUpper ≪≫ eConj ≪≫ I.mapIso eA.symm
  have hδT := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (kpOppositeParabolic_radical_isLimitOfCompactSubgroups σ (D r) hn B g hg)
  let eT := (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso
    T.isSemidirectDecomposition rfl hδT τ.obj
  let e' : P'.obj ≅ ((kpOppositeNormalizedInduction σ (D r) hn ε B).obj τ).obj := e ≪≫ eT.symm
  obtain ⟨p, hp⟩ := hquot
  refine kpIrreducibilityCriterion F r n σ (D r) hn ε B τ π hτ.1 hπnt hπfin hsub
    ⟨e'.inv ≫ p, ?_⟩ hmult
  intro y
  obtain ⟨x, rfl⟩ := hp y
  refine ⟨SmoothRep.hom e'.hom x, ?_⟩
  have hx : SmoothRep.hom e'.inv (SmoothRep.hom e'.hom x) = x :=
    congrArg (fun f => SmoothRep.hom f x) e'.hom_inv_id
  change SmoothRep.hom p (SmoothRep.hom e'.inv (SmoothRep.hom e'.hom x)) = _
  rw [hx]

end Langlands.KazhdanPatterson
