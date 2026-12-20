import Langlands.Endoscopy.Tempered.MinimalKottwitzStatement
import Langlands.Endoscopy.Tempered.WeilTransferProof
import Langlands.Endoscopy.Tempered.SplitTraceProof
import Langlands.Endoscopy.Tempered.EvenTraceProof
import Langlands.Endoscopy.Tempered.UnitaryTraceProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines

variable {F : Type} [Field F] [CharZero F]

theorem MatrixTrace.realizes {V : Type} [AddCommGroup V] [Module F V]
    {β : LinearMap.BilinForm F V} {C : CartanLines F} (h : MatrixTrace β C) :
    TraceCartan.Realizes β C := by
  cases h with
  | split b n => exact SplitBC.splitTrace F b n
  | even m d => exact EvenOrthogonal.evenTrace F m d
  | unitary a n => exact (UnitaryRegular.unitaryTrace F a n).2

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem OppositeIsotropic.index (ψ : UnitaryAdditiveCharacter F) {V : Type} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    {q : QuadraticForm F V} (h : OppositeIsotropic q)
    (hf : IsCharacterOfSecondDegree (fun x => ψ.complex (q x))) :
    weilIndex (fun x => ψ.complex (q x)) = 1 := by
  obtain ⟨e, hu, hw⟩ := h
  rename_i U W _ _ _ _ _ _
  let E : ((Fin 0 → F) × U × W) ≃ₗ[F] V := LinearEquiv.uniqueProd.trans e
  have hs : LinearMap.BilinForm.IsSymm q.polarBilin := ⟨QuadraticMap.polar_comm q⟩
  have hn : q.polarBilin.SeparatingLeft := by
    have := t2Space_of_finiteDimensional F V
    intro x hx
    by_contra hne
    have hb := hf.isSelfDualBicharacter
    rw [secondDegreeBicharacter_quadraticForm] at hb
    obtain ⟨K, _, hk⟩ := hb.small {x}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
    apply hk x _ (Set.mem_singleton x)
    intro y _
    change ψ.complex (q.polarBilin y x) = 1
    rw [hs.eq, hx, AddChar.map_zero_eq_one]
  have h₁ (u : U) (t : Fin 0 → F) (y : U) : q.polarBilin (E (0,u,0)) (E (t,y,0)) = 0 := by
    change QuadraticMap.polar q (e (u,0)) (e (y,0)) = 0
    simp [QuadraticMap.polar, ← map_add, hu]
  have h₂ (w : W) (t : Fin 0 → F) (r : W) : q.polarBilin (E (0,0,w)) (E (t,0,r)) = 0 := by
    change QuadraticMap.polar q (e (0,w)) (e (0,r)) = 0
    simp [QuadraticMap.polar, ← map_add, hw]
  have he : (fun x => ψ.complex (q x)) = halfDiagonal ψ q.polarBilin := by
    funext x
    simp [halfDiagonal, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self]
  rw [he, (triangularWeil ψ q.polarBilin E hs hn h₁ h₂).2.2]
  rw [diagonal_index ψ (fun _ : Fin 0 => (1 : Fˣ)) _ (ContinuousAddEquiv.refl _)]
  · simp
  · intro x
    rw [Subsingleton.elim x 0, map_zero]
    simp

private theorem source_ratio (u v : ℂ) (s t t' : ℂˣ)
    (h : u / v * ((t : ℂ) / (t' : ℂ)) = 1) (h' : v = (s : ℂ) / (t' : ℂ)) :
    u = (s : ℂ) / (t : ℂ) := by
  rw [h'] at h
  field_simp at h ⊢
  exact h

theorem minimalKottwitz : MinimalKottwitzStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ V V' V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    β β' β₁ β₂ C C₁ C₂ h hC h₁ h₂ e he D ht ht' hd
  have hc := (traceCartan T ψ μ).2 β β' β₁ β₂ C C₁ C₂ h hC.realizes h₁.realizes h₂.realizes
    e he D.Δw D.Δopp D.related (by rw [D.whittaker, ht, ht', hd])
  have hr := (weilTransfer.2 ψ β β' D.qS D.q D.Q D.q' D.Q' D.e D.e'
    D.common D.extra D.εS D.εT D.εT' D.Δw D.Δs D.Δopp D.nonsingular
    D.decomp D.decomp' D.rescale D.rescale' D.related D.whittaker D.opposite).1
  have hk : D.Kottwitz ↔ weilIndex (fun x => ψ.complex (D.Q' x)) =
      (D.εS ψ : ℂ) / (D.εT' ψ : ℂ) := by
    refine ⟨fun hK => hK.2, fun he' => ⟨?_, he'⟩⟩
    exact source_ratio _ _ (D.εS ψ) (D.εT ψ) (D.εT' ψ) (hr.symm.trans hc) he'
  refine ⟨hc, hk, ?_⟩
  intro hs hp
  have hi := hp.index ψ (weilTransfer.1 D.rescale').1
  exact hk.mpr (by rw [hi, hs, div_self (D.εT' ψ).ne_zero])

end Langlands.Endoscopy.Tempered
