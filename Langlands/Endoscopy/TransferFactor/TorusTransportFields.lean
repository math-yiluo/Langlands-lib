import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.Endoscopy.TransferFactor.InvariantUniquenessProof
import Langlands.Endoscopy.TransferFactor.TorusTransporter
import Langlands.Endoscopy.TransferFactor.TransportSteps
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoMaximalProof
import Langlands.GroupScheme.SimplyConnected.LocalQuotientSurjectivity
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof

/-! # Transport of tori: the conjugation `T → T'` -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Conj

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Let `y γ y⁻¹ = i(γ_T)` and `y' γ y'⁻¹ = i'(γ_{T'})` in a group `G(K)`, with `i`, `i'` the
point maps of commutative group schemes `T`, `T'`. If the centralizer of `i(γ_T)` lies in
`i(T(K))`, then `i'(T'(K)) ⊆ x i(T(K)) x⁻¹` for `x = y' y⁻¹`. -/
theorem exists_conj_eq_of_centralizer {G : GroupScheme (Spec (CommRingCat.of F))}
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    (γG y y' : affinePoints G (CommAlgCat.of F K)) (γT : affinePoints T.toGrp (CommAlgCat.of F K))
    (γT' : affinePoints T'.toGrp (CommAlgCat.of F K))
    (hy : y * γG * y⁻¹ = affinePointsTarget T.toGrp i (CommAlgCat.of F K) γT)
    (hy' : y' * γG * y'⁻¹ = affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) γT')
    (hc : ∀ g : affinePoints G (CommAlgCat.of F K),
      g * affinePointsTarget T.toGrp i (CommAlgCat.of F K) γT =
          affinePointsTarget T.toGrp i (CommAlgCat.of F K) γT * g →
        g ∈ (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range)
    (p : affinePoints T'.toGrp (CommAlgCat.of F K)) :
    ∃ q : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) p =
        (y' * y⁻¹) * affinePointsTarget T.toGrp i (CommAlgCat.of F K) q * (y' * y⁻¹)⁻¹ := by
  set P := affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) p
  set C' := affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) γT'
  have hx : affinePointsTarget T.toGrp i (CommAlgCat.of F K) γT =
      (y' * y⁻¹)⁻¹ * C' * (y' * y⁻¹) := by
    rw [← hy, ← hy']
    group
  have hp : P * C' = C' * P := by
    simp only [P, C']
    rw [← map_mul, ← map_mul, mul_comm]
  obtain ⟨q, hq⟩ := hc ((y' * y⁻¹)⁻¹ * P * (y' * y⁻¹)) (by
    rw [hx]
    calc (y' * y⁻¹)⁻¹ * P * (y' * y⁻¹) * ((y' * y⁻¹)⁻¹ * C' * (y' * y⁻¹)) =
          (y' * y⁻¹)⁻¹ * (P * C') * (y' * y⁻¹) := by group
      _ = (y' * y⁻¹)⁻¹ * (C' * P) * (y' * y⁻¹) := by rw [hp]
      _ = (y' * y⁻¹)⁻¹ * C' * (y' * y⁻¹) * ((y' * y⁻¹)⁻¹ * P * (y' * y⁻¹)) := by group)
  refine ⟨q, ?_⟩
  rw [hq]
  group

/-- In the situation of `exists_conj_eq_of_centralizer` over `F`: `γ = γ_G` is an `F`-point,
`γ_T`, `γ_{T'}` are `F`-points, and the centralizers of `i(γ_T)` and `i'(γ_{T'})` lie in
`i(T(K))` and `i'(T'(K))`. Then `x⁻¹ σ(x) ∈ i(T(K))` for `x = y' y⁻¹` and every
`σ ∈ Aut(K/F)`. -/
theorem conj_inv_conjugate_mem_range {G : GroupScheme (Spec (CommRingCat.of F))}
    {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (i' : T'.toGrp ⟶ G)
    (γG : affinePoints G (CommAlgCat.of F F)) (y y' : affinePoints G (CommAlgCat.of F K))
    (γT : affinePoints T.toGrp (CommAlgCat.of F F))
    (γT' : affinePoints T'.toGrp (CommAlgCat.of F F))
    (hy : y * GaloisPoint.extend F K G γG * y⁻¹ =
      affinePointsTarget T.toGrp i (CommAlgCat.of F K) (GaloisPoint.extend F K T.toGrp γT))
    (hy' : y' * GaloisPoint.extend F K G γG * y'⁻¹ =
      affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) (GaloisPoint.extend F K T'.toGrp γT'))
    (hc : ∀ g : affinePoints G (CommAlgCat.of F K),
      g * affinePointsTarget T.toGrp i (CommAlgCat.of F K) (GaloisPoint.extend F K T.toGrp γT) =
          affinePointsTarget T.toGrp i (CommAlgCat.of F K)
            (GaloisPoint.extend F K T.toGrp γT) * g →
        g ∈ (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range)
    (hc' : ∀ g : affinePoints G (CommAlgCat.of F K),
      g * affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
          (GaloisPoint.extend F K T'.toGrp γT') =
          affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
            (GaloisPoint.extend F K T'.toGrp γT') * g →
        g ∈ (affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)).range)
    (σ : K ≃ₐ[F] K) :
    (y' * y⁻¹)⁻¹ * GaloisPoint.conjugate F K G σ (y' * y⁻¹) ∈
      (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range := by
  -- `σ(y) y⁻¹` centralizes `i(γ_T)`, so it lies in `i(T(K))`; likewise for `y'`.
  have key : ∀ {S : CommGroupScheme (Spec (CommRingCat.of F))} (j : S.toGrp ⟶ G)
      (z : affinePoints G (CommAlgCat.of F K)) (γS : affinePoints S.toGrp (CommAlgCat.of F F)),
      z * GaloisPoint.extend F K G γG * z⁻¹ =
          affinePointsTarget S.toGrp j (CommAlgCat.of F K) (GaloisPoint.extend F K S.toGrp γS) →
      GaloisPoint.conjugate F K G σ z * z⁻¹ *
          affinePointsTarget S.toGrp j (CommAlgCat.of F K) (GaloisPoint.extend F K S.toGrp γS) =
        affinePointsTarget S.toGrp j (CommAlgCat.of F K) (GaloisPoint.extend F K S.toGrp γS) *
          (GaloisPoint.conjugate F K G σ z * z⁻¹) := by
    intro S j z γS hz
    have hσ := congrArg (GaloisPoint.conjugate F K G σ) hz
    rw [map_mul, map_mul, map_inv, GaloisPoint.conjugate_extend, ← LocalQuotientSurjectivity.affinePointsTarget_conjugate,
      GaloisPoint.conjugate_extend] at hσ
    set C := affinePointsTarget S.toGrp j (CommAlgCat.of F K) (GaloisPoint.extend F K S.toGrp γS)
    set z₁ := GaloisPoint.conjugate F K G σ z
    set γe := GaloisPoint.extend F K G γG
    calc z₁ * z⁻¹ * C = z₁ * z⁻¹ * (z * γe * z⁻¹) := by rw [hz]
      _ = (z₁ * γe * z₁⁻¹) * (z₁ * z⁻¹) := by group
      _ = C * (z₁ * z⁻¹) := by rw [hσ]
  obtain ⟨r, hr⟩ := hc _ (key i y γT hy)
  obtain ⟨r', hr'⟩ := hc' _ (key i' y' γT' hy')
  obtain ⟨q, hq⟩ := exists_conj_eq_of_centralizer i i' (GaloisPoint.extend F K G γG) y y'
    (GaloisPoint.extend F K T.toGrp γT) (GaloisPoint.extend F K T'.toGrp γT') hy hy' hc r'
  have e1 : GaloisPoint.conjugate F K G σ y' =
      (y' * y⁻¹) * affinePointsTarget T.toGrp i (CommAlgCat.of F K) q * (y' * y⁻¹)⁻¹ * y' := by
    rw [← hq, hr', inv_mul_cancel_right]
  have e2 : GaloisPoint.conjugate F K G σ y =
      affinePointsTarget T.toGrp i (CommAlgCat.of F K) r * y := by
    rw [hr, inv_mul_cancel_right]
  refine ⟨q * r⁻¹, ?_⟩
  rw [map_mul (GaloisPoint.conjugate F K G σ), map_inv (GaloisPoint.conjugate F K G σ), e1, e2,
    map_mul, map_inv]
  group

/-- Let `i : T → G`, `i' : T' → G` be maximal tori of a smooth affine group over `F`, `K` a
separable closure of `F`, and `y, y' ∈ G(K)` with `y γ y⁻¹ = i(γ_T)` and `y' γ y'⁻¹ = i'(γ_{T'})`
for `F`-points `γ ∈ G(F)`, `γ_T ∈ T(F)`, `γ_{T'} ∈ T'(F)`. If the centralizers of `i(γ_T)` and
`i'(γ_{T'})` in `G(K)` lie in `i(T(K))` and `i'(T'(K))`, there is an isomorphism `φ : T ≅ T'`
over `F` acting on `K`-points as conjugation by `x = y' y⁻¹`. -/
theorem exists_torusIso_of_centralizer [IsSepClosure F K] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (γG : affinePoints G (CommAlgCat.of F F)) (y y' : affinePoints G (CommAlgCat.of F K))
    (γT : affinePoints T.toGrp (CommAlgCat.of F F))
    (γT' : affinePoints T'.toGrp (CommAlgCat.of F F))
    (hy : y * GaloisPoint.extend F K G γG * y⁻¹ =
      affinePointsTarget T.toGrp i (CommAlgCat.of F K) (GaloisPoint.extend F K T.toGrp γT))
    (hy' : y' * GaloisPoint.extend F K G γG * y'⁻¹ =
      affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) (GaloisPoint.extend F K T'.toGrp γT'))
    (hc : ∀ g : affinePoints G (CommAlgCat.of F K),
      g * affinePointsTarget T.toGrp i (CommAlgCat.of F K) (GaloisPoint.extend F K T.toGrp γT) =
          affinePointsTarget T.toGrp i (CommAlgCat.of F K)
            (GaloisPoint.extend F K T.toGrp γT) * g →
        g ∈ (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range)
    (hc' : ∀ g : affinePoints G (CommAlgCat.of F K),
      g * affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
          (GaloisPoint.extend F K T'.toGrp γT') =
          affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
            (GaloisPoint.extend F K T'.toGrp γT') * g →
        g ∈ (affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)).range) :
    ∃ φ : T ≅ T', ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
        (y' * y⁻¹) * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * (y' * y⁻¹)⁻¹ :=
  exists_iso_of_conj (K := K) i hi i' hi' (y' * y⁻¹)
    (exists_conj_eq_of_centralizer i i' (GaloisPoint.extend F K G γG) y y'
      (GaloisPoint.extend F K T.toGrp γT) (GaloisPoint.extend F K T'.toGrp γT') hy hy' hc)
    (conj_inv_conjugate_mem_range i i' γG y y' γT γT' hy hy' hc hc')

end Conj

section SimplyConnected

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Let `a₀` be a choice of simply connected cover `G_sc → G`, `i : T → G`, `i' : T' → G`
maximal tori, `T_sc`, `T'_sc` their preimages in `G_sc`, and `x ∈ G_sc(K)` with image `x̄` in
`G(K)`. If `i'(T'(K)) ⊆ x̄ i(T(K)) x̄⁻¹` and `x̄⁻¹ σ(x̄) ∈ i(T(K))` for every `σ ∈ Aut(K/F)`, there
is an isomorphism `φ_sc : T_sc ≅ T'_sc` over `F` acting on `K`-points as conjugation by `x`:
`T_sc(K)` is the preimage of `T(K)` in `G_sc(K)`. -/
theorem exists_scTorusIso_of_conj (a₀ : AlgebraicFundamentalGroup.Choice F G)
    [IsAffineHom a₀.cover.X.hom] {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hle : ∀ p : affinePoints T'.toGrp (CommAlgCat.of F K),
      ∃ q : affinePoints T.toGrp (CommAlgCat.of F K),
        affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) p =
          coverPoints F K a₀ x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) q *
            (coverPoints F K a₀ x)⁻¹)
    (hgal : ∀ σ : K ≃ₐ[F] K, (coverPoints F K a₀ x)⁻¹ *
        GaloisPoint.conjugate F K G σ (coverPoints F K a₀ x) ∈
      (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range) :
    ∃ φsc : (choiceWithTorus a₀ i hi).scTorus ≅ (choiceWithTorus a₀ i' hi').scTorus,
      ∀ t : affinePoints (choiceWithTorus a₀ i hi).scTorus.toGrp (CommAlgCat.of F K),
        scTorusPoints F K (choiceWithTorus a₀ i' hi')
            (affinePointsTarget _ (CommGroupScheme.groupHom φsc.hom) (CommAlgCat.of F K) t) =
          x * scTorusPoints F K (choiceWithTorus a₀ i hi) t * x⁻¹ := by
  have : Smooth a₀.cover.X.hom :=
    a₀.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.smooth
  refine exists_iso_of_conj (K := K) (choiceWithTorus a₀ i hi).scInclusion
    (choiceWithTorus a₀ i hi).scInclusion_isMaximalTorus
    (choiceWithTorus a₀ i' hi').scInclusion
    (choiceWithTorus a₀ i' hi').scInclusion_isMaximalTorus x ?_ ?_
  · intro p
    obtain ⟨q, hq⟩ := hle (affinePointsTarget _
      (CommGroupScheme.groupHom (choiceWithTorus a₀ i' hi').scToTorus) (CommAlgCat.of F K) p)
    have hq' : coverPoints F K a₀ (scTorusPoints F K (choiceWithTorus a₀ i' hi') p) =
        coverPoints F K a₀ x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) q *
          (coverPoints F K a₀ x)⁻¹ := by
      rw [← hq]
      exact (scTorusPoints_square F K (choiceWithTorus a₀ i' hi') p).symm
    obtain ⟨s, hs⟩ := exists_scTorusPoints_eq F K (choiceWithTorus a₀ i hi)
      (x⁻¹ * scTorusPoints F K (choiceWithTorus a₀ i' hi') p * x) q (by
        change coverPoints F K a₀ _ = affinePointsTarget T.toGrp i (CommAlgCat.of F K) q
        rw [map_mul, map_mul, map_inv, hq']
        group)
    refine ⟨s, ?_⟩
    change _ = x * scTorusPoints F K (choiceWithTorus a₀ i hi) s * x⁻¹
    rw [hs]
    group
  · intro σ
    obtain ⟨r, hr⟩ := hgal σ
    obtain ⟨s, hs⟩ := exists_scTorusPoints_eq F K (choiceWithTorus a₀ i hi)
      (x⁻¹ * GaloisPoint.conjugate F K a₀.cover σ x) r (by
        change coverPoints F K a₀ _ = affinePointsTarget T.toGrp i (CommAlgCat.of F K) r
        rw [map_mul, map_inv, LocalQuotientSurjectivity.affinePointsTarget_conjugate, hr])
    exact ⟨s, hs⟩

end SimplyConnected

section Endoscopic

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- Let `i_H : T_H → H` and `i'_H : T'_H → H` be maximal tori of a smooth affine group over `F`,
`K` a separable closure of `F`, and `δ ∈ T_H(F)`, `δ' ∈ T'_H(F)` with
`i_H(δ) = i'_H(δ') = γ_H`. If the centralizer of `γ_H` in `H(K)` lies in `i_H(T_H(K))`, there is
an isomorphism `ψ : T_H ≅ T'_H` over `F` with `i'_H ∘ ψ = i_H` and `ψ(δ) = δ'`. -/
theorem exists_torusHIso_of_centralizer {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [Smooth H.X.hom] {TH TH' : CommGroupScheme (Spec (CommRingCat.of F))}
    (iH : TH.toGrp ⟶ H) (hiH : IsMaximalTorus iH) (iH' : TH'.toGrp ⟶ H)
    (hiH' : IsMaximalTorus iH') (γH : affinePoints H (CommAlgCat.of F F))
    (δ : affinePoints TH.toGrp (CommAlgCat.of F F)) (δ' : affinePoints TH'.toGrp (CommAlgCat.of F F))
    (hδ : affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δ = γH)
    (hδ' : affinePointsTarget TH'.toGrp iH' (CommAlgCat.of F F) δ' = γH)
    (hc : CentralizerLeImage F K iH γH) :
    ∃ ψ : TH ≅ TH', CommGroupScheme.groupHom ψ.hom ≫ iH' = iH ∧
      affinePointsTarget TH.toGrp (CommGroupScheme.groupHom ψ.hom) (CommAlgCat.of F F) δ = δ' := by
  obtain ⟨ψ, hψ⟩ := exists_iso_comp_eq_of_le (K := K) iH hiH iH' hiH' (fun p => by
    obtain ⟨q, hq⟩ := hc (affinePointsTarget TH'.toGrp iH' (CommAlgCat.of F K) p) (by
      rw [← hδ', ← LocalQuotientSurjectivity.affinePointsTarget_extend, ← map_mul, ← map_mul, mul_comm])
    exact ⟨q, hq.symm⟩)
  refine ⟨ψ, hψ, ?_⟩
  have : IsClosedImmersion iH'.hom.hom.left := hiH'.2.1
  have : Mono iH'.hom.hom := Over.mono_of_mono_left _
  apply (cancel_mono iH'.hom.hom).mp
  have h1 := congrArg (fun f : TH.toGrp ⟶ H => δ ≫ f.hom.hom) hψ
  simp only [Grp.comp_hom_hom] at h1
  rw [affinePointsTarget_apply, Category.assoc, h1]
  rw [← affinePointsTarget_apply, ← affinePointsTarget_apply, hδ, hδ']

end Endoscopic

end Langlands.Endoscopy.TransferFactor
