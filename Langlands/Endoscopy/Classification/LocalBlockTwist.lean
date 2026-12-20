import Langlands.Endoscopy.Classification.LocalAubertWeil
import Langlands.Endoscopy.Classification.LocalFactors

/-! # Comparison of block twists before and after diagonal restriction -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind Langlands.FiniteRepresentation
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u v w i g r o l
variable {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {V : Type l} [Group V] [TopologicalSpace V]

private theorem matrices_of_class {n : ℕ} {P Q : ARep nonarchimedean V n}
    (h : aClassOf P = aClassOf Q) :
    ∃ A : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ t,
      Matrix.toLin' (Q.val t).val = A.conj (Matrix.toLin' (P.val t).val) := by
  obtain ⟨g,hg⟩ := Quotient.exact h
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ) := Matrix.toLinAlgEquiv'
  let A := LinearMap.GeneralLinearGroup.toLinearEquiv (Units.map e.toMonoidHom g)
  refine ⟨A, fun t => ?_⟩
  have he : e g.val * e (P.val t).val = e (Q.val t).val * e g.val := by
    rw [← map_mul, ← map_mul]
    exact congrArg e (congrArg Units.val (hg t))
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := A.surjective x
  change e (Q.val t).val (A x) = A (e (P.val t).val (A.symm (A x)))
  rw [A.symm_apply_apply]
  exact DFunLike.congr_fun he.symm x

set_option maxHeartbeats 600000 in
private theorem matrices_of_twist {m n : ℕ} (P : ARep nonarchimedean V m)
    (Q : ARep nonarchimedean V n) (χ : V →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ)))
    (h : (⟨_, aClassOf Q⟩ : Σ k, AClass nonarchimedean V k) =
      ⟨_, twistAClass χ hc (aClassOf P)⟩) :
    ∃ A : (Fin m → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), ∀ w d a,
      Matrix.toLin' (Q.val ((w,d),a)).val = (χ w : ℂ) • A.conj (Matrix.toLin' (P.val ((w,d),a)).val) := by
  have e : n = m := congrArg Sigma.fst h
  subst n
  have he : aClassOf (twistA χ hc P) = aClassOf Q := eq_of_heq (Sigma.mk.inj h).2.symm
  obtain ⟨A,hA⟩ := matrices_of_class he
  refine ⟨A, fun w d a => ?_⟩
  rw [hA]
  change A.conj (Matrix.toLin' (Matrix.GeneralLinearGroup.scalar _ (χ w) *
    P.val ((w,d),a)).val) = _
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, map_smul, map_smul]

/-- Simultaneous realizations of every block on a fixed Weil group. The group
identification is common to every block of the same index. -/
structure BlockModels (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) where
  weil : ∀ (G : Index (Quadratic W)), G.extension = K → (G.Weil ≃* V)
  compare : ∀ G h b, ∃ A : (Fin (B.C.dim b) → ℂ) ≃ₗ[ℂ] (Fin (B.C.dim b) → ℂ),
    ∀ w d a, Matrix.toLin' ((ρ b).val ((weil G h w,d),a)).val =
      A.conj (Matrix.toLin' ((B.block G h b).val ((w,d),a)).val)

namespace BlockModels
variable {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.BlockModels ρ)

/-- Traces of a block in common Weil coordinates, including both special linear factors. -/
theorem trace (G : Index (Quadratic W)) (h : G.extension = K) (b : B.C.Block)
    (w : V) (d a : SL₂) :
    Matrix.trace ((B.block G h b).val (((M.weil G h).symm w,d),a)).val =
      Matrix.trace ((ρ b).val ((w,d),a)).val := by
  obtain ⟨A,hA⟩ := M.compare G h b
  have he := hA ((M.weil G h).symm w) d a
  rw [MulEquiv.apply_symm_apply] at he
  rw [← Matrix.trace_toLin'_eq, ← Matrix.trace_toLin'_eq, he, LinearMap.trace_conj']

include M in
/-- A character twist on one common group suffices across all pairs of indices. -/
theorem weilTwists (tw : ∀ η, B.C.character η → (∀ z, η (B.C.conjugate z) = (η z)⁻¹) →
    ∀ b, ∃ (χ : V →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ))),
      (⟨_,aClassOf (ρ (B.C.twist η b))⟩ : Σ k, AClass nonarchimedean V k) =
        ⟨_,twistAClass χ hc (aClassOf (ρ b))⟩) : B.WeilTwists := by
  intro G H p q η hη hs b
  obtain ⟨χ,hc,ht⟩ := tw η hη hs b
  obtain ⟨U,hU⟩ := matrices_of_twist _ _ χ hc ht
  obtain ⟨A,hA⟩ := M.compare G p b
  obtain ⟨D,hD⟩ := M.compare H q (B.C.twist η b)
  let e := (M.weil G p).trans (M.weil H q).symm
  refine ⟨e, χ.toMonoidHom.comp (M.weil G p).toMonoidHom, (A.trans U).trans D.symm, ?_⟩
  intro w d a
  apply D.conj.injective
  rw [← hD, show M.weil H q (e w) = M.weil G p w from (M.weil H q).apply_symm_apply _,
    hU, hA, map_smul]
  change (χ (M.weil G p w) : ℂ) • _ = (χ (M.weil G p w) : ℂ) • _
  congr 1
  apply LinearMap.ext
  intro x
  let f := Matrix.toLin' ((B.block G p b).val ((w,d),a)).val
  change U (A (f (A.symm (U.symm x)))) =
    D (D.symm (U (A (f (A.symm (U.symm (D (D.symm x))))))))
  rw [D.apply_symm_apply, D.apply_symm_apply]

section Quadratic
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E} {q : Quadratic W} {B : PacketTable.{u,v,w,i,g,r,o} (some q)}

/-- A comparison with the matrices representing the catalog suffices in the unitary case. -/
theorem ofQuadratic (R : ECR.WeilCatalog B.C s)
    (M : B.BlockModels (fun b => (R.realize b).out)) : B.WeilTwists := by
  apply M.weilTwists
  intro η hη h b
  let χ := R.pull.character η hη
  have hc := (finite_selfDual_character χ s.action s.norm_action
    (R.pull.selfDual η hη h)).isCompact.closure
  refine ⟨χ, hc, ?_⟩
  change (⟨_, Quotient.mk _ (R.realize (B.C.twist η b)).out⟩ : ECR.SizedArthur F E) =
      ⟨_, twistAClass χ hc (Quotient.mk _ (R.realize b).out)⟩
  rw [Quotient.out_eq, Quotient.out_eq]
  exact R.twist η hη h b

end Quadratic
end BlockModels

section Ordinary
variable {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none}

/-- A single ordinary matrix catalog with twists specified on full Arthur classes. -/
structure OrdinaryCatalog (B : PacketTable.{u,v,w,i,g,r,o} (W := W) none) where
  rep : ∀ b, ARep nonarchimedean W (B.C.dim b)
  table : ∀ G h b, aClassOf (B.ordinaryBlock G h b) = aClassOf (rep b)
  toUnits : W →* B.C.U
  fixed : ∀ w, B.C.conjugate (toUnits w) = toUnits w
  continuous : ∀ η, B.C.character η → Continuous (η.comp toUnits)
  twist : ∀ η, B.C.character η → (∀ z, η (B.C.conjugate z) = (η z)⁻¹) → ∀ b,
    ∃ (χ : W →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ))), χ.toMonoidHom = η.comp toUnits ∧
      (⟨_,aClassOf (rep (B.C.twist η b))⟩ : Σ k, AClass nonarchimedean W k) =
        ⟨_,twistAClass χ hc (aClassOf (rep b))⟩

namespace OrdinaryCatalog
variable (M : B.OrdinaryCatalog)

private def weil (G : Index (Quadratic W)) (h : G.extension = none) : G.Weil ≃* W := by
  cases G with
  | unitary => cases h
  | _ => exact MulEquiv.refl W

def models : B.BlockModels M.rep where
  weil := weil
  compare G h b := by
    obtain ⟨A,hA⟩ := matrices_of_class (M.table G h b)
    refine ⟨A, ?_⟩
    cases G with
    | unitary => cases h
    | _ => exact fun w d a => hA ((w,d),a)

include M in
theorem weilTwists : B.WeilTwists := by
  apply M.models.weilTwists
  intro η hη h b
  obtain ⟨χ,hc,_,he⟩ := M.twist η hη h b
  exact ⟨χ,hc,he⟩

/-- Restrict the same full twist to the Weil diagonal. -/
def blocks [IsTopologicalGroup W] (ν : WeilNorm W) : B.OrdinaryBlocks ν where
  rep := M.rep
  table := M.table
  toUnits := M.toUnits
  fixed := M.fixed
  continuous := M.continuous
  twist η hη h b := by
    obtain ⟨χ,hc,hχ,he⟩ := M.twist η hη h b
    rw [← hχ]
    obtain ⟨A,hA⟩ := matrices_of_twist _ _ χ hc he
    refine ⟨Representation.Equiv.mk A.symm ?_⟩
    intro w
    apply LinearMap.ext
    intro y
    change (Fin (B.C.dim (B.C.twist η b)) → ℂ) at y
    let d := ν.diagonal w
    let f := Matrix.toLin' ((M.rep b).val ((w,d),d)).val
    change A.symm (Matrix.toLin' ((M.rep (B.C.twist η b)).val ((w,d),d)).val y) =
      (χ w : ℂ) • f (A.symm y)
    rw [hA, LinearMap.smul_apply, map_smul]
    exact congrArg ((χ w : ℂ) • ·) (A.symm_apply_apply (f (A.symm y)))

end OrdinaryCatalog
end Ordinary
end Langlands.Endoscopy.Classification.PacketTable
