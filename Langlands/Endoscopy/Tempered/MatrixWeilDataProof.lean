import Langlands.Endoscopy.Tempered.MatrixWeilDataStatement
import Langlands.Endoscopy.Tempered.TraceWeilDataProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField LocalFactor.PadicAbelian Theta CartanLines
namespace ToralEmbedding
open Module Triangular TraceCartan
variable {F S U W V : Type} [Field F] [CharZero F] [AddCommGroup S] [Module F S]
  [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]

def size (C : CartanLines F) := C.trivial + C.quadratic + C.middle

omit [CharZero F] in
private theorem sizes {C C₁ C₂ : CartanLines F} (h : Endoscopic C C₁ C₂) :
    size C = size C₁ + size C₂ := by
  cases h <;> simp [size, split, evenSO, CartanLines.unitary] <;> omega

private theorem rank_blocks (a : Fˣ) (s k z m : ℕ) :
    finrank F (Blocks a s k z m) = size (⟨s+k,k+z,m,a⟩ : CartanLines F) := by
  have ht : Function.Surjective (Algebra.trace F (Extension a)) := by
    intro x
    refine ⟨⟨x/2,0⟩, ?_⟩
    rw [trace_apply]; dsimp; ring
  have hk : finrank F (TraceZero a) = 1 := by
    have h := (Algebra.trace F (Extension a)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ht, finrank_top, finrank_self, QuadraticAlgebra.finrank_eq_two] at h
    unfold TraceZero
    omega
  simp only [Blocks, finrank_prod, finrank_pi_fintype, hk, Extension, QuadraticAlgebra.finrank_eq_two,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_self, size]
  omega

private theorem graph [FiniteDimensional F S] [FiniteDimensional F W]
    (p : U →ₗ[F] W →ₗ[F] F) [p.IsPerfPair] (b : LinearMap.BilinForm F S)
    (hs : b.IsSymm) (hr : finrank F S ≤ finrank F W) :
    ∃ l : S →ₗ[F] U, ∃ j : S →ₗ[F] W, ∀ s t, p (l s) (j t) + p (l t) (j s) = b s t := by
  obtain ⟨j,hj⟩ := finrank_le_iff_exists_linearMap.mp hr
  obtain ⟨a,ha⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let l := p.toPerfPair.symm.toLinearMap.comp ((2 : F)⁻¹ • (a.dualMap.comp b))
  have hl (s t : S) : p (l s) (j t) = (2 : F)⁻¹ * b s t := by
    have hat : a (j t) = t := LinearMap.congr_fun ha t
    change p (p.toPerfPair.symm _) (j t) = _
    rw [LinearMap.apply_symm_toPerfPair_self]
    change (2 : F)⁻¹ * b s (a (j t)) = _
    rw [hat]
  exact ⟨l, j, fun s t => by rw [hl, hl, hs.eq t s]; ring⟩

private theorem embed [FiniteDimensional F S] [FiniteDimensional F V]
    [ValuativeRel F] [TopologicalSpace F] [TopologicalSpace V] [IsModuleTopology F V]
    [IsNonarchimedeanLocalField F]
    (ψ : UnitaryAdditiveCharacter F) (β : LinearMap.BilinForm F V) (C : CartanLines F)
    (h : Realizes β C) (b : LinearMap.BilinForm F S) (hs : b.IsSymm)
    (hr : finrank F S = size C) (hn : 3 * size C ≤ finrank F V) :
    ∃ ι : S →ₗ[F] V, ∀ s t, β (ι s) (ι t) = b s t := by
  cases h with
  | blocks a s k z m e hsym hsep hu hw _ =>
    let := moduleTopology F (Blocks a s k z m)
    have hp := (triangularWeil ψ β e hsym hsep hu hw).1
    have he := e.finrank_eq
    rw [finrank_prod, rank_blocks, finrank_prod, finrank_of_isPerfPair (crossPair β e)] at he
    obtain ⟨l,j,hl⟩ := graph (crossPair β e) b hs (by omega)
    let ι := e.toLinearMap.comp ((0 : S →ₗ[F] Blocks a s k z m).prod (l.prod j))
    have hi (x : S) : ι x = e (0,l x,0) + e (0,0,j x) := by
      rw [← map_add]; change e (0,l x,j x) = _; simp
    refine ⟨ι, fun x y => ?_⟩
    rw [hi, hi, map_add β, LinearMap.add_apply, map_add, map_add, hu, hw,
      zero_add, add_zero, hsym.eq (e (0,0,j x))]
    exact hl x y

inductive Triangle (β : LinearMap.BilinForm F V) (n : ℕ) : Prop where
  | mk {T A B : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
      [AddCommGroup A] [Module F A] [FiniteDimensional F A]
      [AddCommGroup B] [Module F B] [FiniteDimensional F B]
      (d : (T × A × B) ≃ₗ[F] V) (hd : finrank F T = n)
      (hs : β.IsSymm) (hu : ∀ u s y, β (d (0,u,0)) (d (s,y,0)) = 0)
      (hw : ∀ w t r, β (d (0,0,w)) (d (t,0,r)) = 0) : Triangle β n

theorem triangle {β : LinearMap.BilinForm F V} {C : CartanLines F}
    (h : MatrixTrace β C) : Triangle β (size C) := by
  cases h.realizes with
  | blocks a s k z m e hs _ hu hw _ => exact .mk e (rank_blocks a s k z m) hs hu hw

omit [CharZero F] in
theorem product {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    {β : LinearMap.BilinForm F V} {b : LinearMap.BilinForm F X} {c : LinearMap.BilinForm F Y}
    {m n : ℕ} (hb : Triangle b m) (hc : Triangle c n) (e : V ≃ₗ[F] X × Y)
    (he : ∀ x y, β x y = b (e x).1 (e y).1 + c (e x).2 (e y).2) : Triangle β (m+n) := by
  obtain ⟨f,hf,hs,hu,hw⟩ := hb
  rename_i T A B _ _ _ _ _ _ _ _ _
  obtain ⟨g,hg,hs',hu',hw'⟩ := hc
  rename_i T' A' B' _ _ _ _ _ _ _ _ _
  let d : ((T × T') × (A × A') × (B × B')) ≃ₗ[F] V :=
    ((LinearEquiv.refl F (T × T')).prodCongr (LinearEquiv.prodProdProdComm F A A' B B')).trans
      ((LinearEquiv.prodProdProdComm F T T' (A × B) (A' × B')).trans ((f.prodCongr g).trans e.symm))
  have hd (s : T × T') (u : A × A') (w : B × B') :
      e (d (s,u,w)) = (f (s.1,u.1,w.1),g (s.2,u.2,w.2)) := e.apply_symm_apply _
  refine .mk d (by rw [finrank_prod,hf,hg]) ⟨fun x y => by rw [he,he y,hs.eq,hs'.eq]⟩ ?_ ?_
  · intro u s y
    rw [he, hd, hd]
    exact (congrArg₂ (· + ·) (hu u.1 s.1 y.1) (hu' u.2 s.2 y.2)).trans (add_zero _)
  · intro w s r
    rw [he, hd, hd]
    exact (congrArg₂ (· + ·) (hw w.1 s.1 r.1) (hw' w.2 s.2 r.2)).trans (add_zero _)

end ToralEmbedding
open ToralEmbedding

theorem matrixWeilData : MatrixWeilDataStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ V V' V₁ V₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    β β' β₁ β₂ C C₁ C₂ h hC h₁ h₂ e he hdim Δw Δspl hΔ hwh
  have hh := product (triangle h₁) (triangle h₂) e he
  rw [← sizes h] at hh
  obtain ⟨z,hz,hs,hu,hw⟩ := hh
  obtain ⟨ι,hι⟩ := embed ψ β C hC.realizes (Triangular.toralPart β' z)
    ⟨fun s t => hs.eq (z (s,0)) (z (t,0))⟩ hz hdim
  obtain ⟨D,hK,h₃,h₄,h₅,ht,ht',hs',hq,hq',ho,_⟩ :=
    traceWeilData T ψ μ β β' β₁ β₂ C C₁ C₂ h hC h₁ h₂ e he z ι hu hw hι Δw Δspl hΔ hwh
  exact ⟨D,hK,h₃,h₄,h₅,ht,ht',hs',hq,hq',ho⟩

end Langlands.Endoscopy.Tempered
