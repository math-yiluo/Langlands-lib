import Langlands.Endoscopy.Classification.LocalPrincipalShifts

/-! # Removing small shifts from principal coset descent -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open SimultaneousTransfer BaseChange HarmonicAnalysis Hecke Filter
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts
variable {M : LocalGroup.{b}} {τ : MulAut M.X}

private theorem orbital_eq [SecondCountableTopology M.X] (p q : M.X)
    {J J' : Subgroup M.X} (hp : J ≤ (TwistedSpace.ofAut τ).centralizer p)
    (hq : J' ≤ (TwistedSpace.ofAut τ).centralizer q)
    (μ : OrbitMeasure M.haar J) (ν : OrbitMeasure M.haar J')
    (hJ : J = J') (hμ : HEq ν μ) (f : SchwartzBruhat M.X)
    (hf : ∀ x, f ((TwistedSpace.ofAut τ).conj x p) = f ((TwistedSpace.ofAut τ).conj x q)) :
    orbital (TwistedSpace.ofAut τ) p hp μ 1 f = orbital (TwistedSpace.ofAut τ) q hq ν 1 f := by
  subst J'
  obtain rfl := eq_of_heq hμ
  have he : weightedOrbit (TwistedSpace.ofAut τ) p hp 1 f =
      weightedOrbit (TwistedSpace.ofAut τ) q hq 1 f := by
    unfold weightedOrbit
    split
    · funext y
      induction y using Quotient.inductionOn with
      | _ x => exact congrArg ((↑((1 : M.X →* ℂˣ) x) : ℂ) * ·) (hf x)
    · rfl
  unfold orbital
  rw [he]

theorem Orbit.Shift.value_eq {z : Subgroup.center M.X} {p q : Orbit M τ}
    (h : Orbit.Shift z p q) (f : SchwartzBruhat M.X)
    (hf : ∀ m, f (z.val * m) = f m) : p.value f = q.value f := by
  let := p.second
  have hc (x : M.X) : (TwistedSpace.ofAut τ).conj x q.point =
      z.val * (TwistedSpace.ofAut τ).conj x p.point := by
    change x⁻¹ * q.point * τ x = z.val * (x⁻¹ * p.point * τ x)
    rw [h.1, ← mul_assoc, Subgroup.mem_center_iff.mp z.property x⁻¹]
    simp only [mul_assoc]
  have he : (TwistedSpace.ofAut τ).centralizer p.point =
      (TwistedSpace.ofAut τ).centralizer q.point := by
    ext x
    change (TwistedSpace.ofAut τ).conj x p.point = p.point ↔
      (TwistedSpace.ofAut τ).conj x q.point = q.point
    rw [hc, h.1, mul_right_inj]
  unfold Orbit.value
  rw [h.2.1]
  exact congrArg ((p.discriminant : ℂ) * ·)
    (orbital_eq p.point q.point le_rfl le_rfl p.measure q.measure he h.2.2 f
      (fun x => by rw [hc, hf]))

private theorem coset_shift [NonarchimedeanGroup M.X] {z : Subgroup.center M.X}
    {p q : Orbit M τ} (h : Orbit.Shift z p q) (J : OpenSubgroup M.X)
    (hc : IsCompact (J : Set M.X)) (hz : z.val ∈ J) (m : M.X) :
    p.value (Jacquet.DeepLevel.coset M.haar J hc m) =
      q.value (Jacquet.DeepLevel.coset M.haar J hc m) := by
  apply h.value_eq
  intro y
  change haarScale m * HeckeAlgebra.normalizedIndicator M.haar J hc (z.val * y * m⁻¹) =
    haarScale m * HeckeAlgebra.normalizedIndicator M.haar J hc (y * m⁻¹)
  rw [mul_assoc]
  exact congrArg (haarScale m * ·)
    ((HeckeAlgebra.normalizedIndicator_mem_biInvariant M.haar J hc).1 ⟨z.val, hz⟩ (y * m⁻¹))

end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts

set_option maxHeartbeats 900000 in
theorem principalShifts : PrincipalShiftsStatement.{u,v,w,i,g,r,o,a,b,d} := by
  intro W _ _ K B D x z p _ E H Y A hd s hs φ ψ
  dsimp only [PrincipalData.CosetDescent, PrincipalData.enlarge] at hd
  obtain ⟨C, C', χ, hc, hc', he⟩ := hd s hs φ ψ
  refine ⟨C, C', χ, hc, hc', ?_⟩
  filter_upwards [he] with n hn
  intro R hR
  obtain ⟨k, L, ι, hf, ht, ho⟩ := hn R hR
  have aux (b : ↥(weyl x.G s)) (j : Fin (k b)) :
      ∃ (U : ↥(A.levis s hs b.val))
        (e : (L b j).val.source ≃ U.val.source) (e' : (L b j).val.target ≃ U.val.target),
        (∀ t, (L b j).val.factor t.val = U.val.factor (e t).val) ∧
        (∀ t m, t.val.value (C.base hc m) = (e t).val.value (C.base hc m)) ∧
        (∀ t m, t.val.value ((C' b).base (hc' b) m) =
          (e' t).val.value ((C' b).base (hc' b) m)) := by
    obtain ⟨z', w', hz, hw, U, hU, e, e', hu, hv⟩ :=
      (L b j).property C.preimage (C' b).preimage
    refine ⟨⟨U, hU⟩, e, e', fun t => (hu t).2, ?_, ?_⟩
    · let := C.na
      exact fun t m => coset_shift (hu t).1 C.preimage hc hz m
    · let P := A.ordinary (project x.G s b.val)
      let := P.na
      let : NonarchimedeanGroup P.levi.X := inferInstanceAs (NonarchimedeanGroup P.M)
      exact fun t m => coset_shift (hv t) (C' b).preimage (hc' b) hw m
  choose U e e' hf' ht' ho' using aux
  refine ⟨k, U, fun b j t => ι b j ((e b j).symm t), ?_, ?_, ?_⟩
  · intro b j t
    rw [hf, hf', Equiv.apply_symm_apply]
  · intro h hh t
    rw [ht h hh t]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    refine Fintype.sum_equiv (e b j) _ _ fun y => ?_
    simp only [Equiv.symm_apply_apply, ht' b j y h]
  · intro b h hh
    rw [ho b h hh]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_attach (L b j).val.target, ← Finset.sum_attach (U b j).val.target,
      Finset.attach_eq_univ, Finset.attach_eq_univ]
    exact Fintype.sum_equiv (e' b j) _ _ fun y => ho' b j y h

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification
