import Langlands.Endoscopy.Weighted.RegularExclusion
import Langlands.Endoscopy.Weighted.AuxiliaryRowsProof

/-! # Auxiliary regular descent at a central translate -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted

universe u v w t e l a b i k m z s w' e' l'

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Λ : Type z} [Fintype Λ] {W : Λ → LieDescentRow.{t,a,b,i,k,m} F}

/-- Merge all the group fibres at the single contributing central coset. -/
theorem LieDescentRow.Groups.singleton {I : Type*} [Fintype I] {J : I → ℂ}
    {C : Type*} (c : C) (f : C → ℂ) (h : LieDescentRow.Groups W J)
    (hf : f c = ∑ r, J r) :
    LieDescentRow.Groups W (fun z : (↑({c} : Finset C) : Type _) => f z.val) := by
  let _ : ∀ d, Fintype (W d).D.C := fun _ => Fintype.ofFinite _
  have hs := hf.trans (LieDescentRow.sum_eq W h)
  obtain ⟨n, hn, -⟩ := h
  refine ⟨n, hn, fun _ _ _ => ⟨c, Finset.mem_singleton_self c⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain rfl := Finset.mem_singleton.mp hx
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [↓reduceIte, hs, LieDescentRow.sum_term, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, inv_mul_cancel_left₀ hn']

namespace Unramified

variable {B : Tests.{u,v}} {C : Type s} [TopologicalSpace C]
  {D : Auxiliary B} {p : B.Index → C}

/-- Heights detect the integral central subgroup and are constant on the
hyperspecial coset. The translate `z` gives that height. -/
structure AuxiliaryHeight.UnitFiber (H : AuxiliaryHeight D p) (j : B.Index) (z : D.C) : Prop where
  kernel : H.v.ker ≤ D.measure.K
  height : ∀ x ∈ D.ordinary.coset, H.h x = H.v z * H.y (p j)

theorem AuxiliaryHeight.UnitFiber.resolves {H : AuxiliaryHeight D p} {j : B.Index} {z : D.C}
    (T : H.UnitFiber j z) : D.Resolves {z} (B.eval j) := by
  have he := eval_mem_geometricAt p j
  refine ⟨fun x _ _ hw => H.r_atCenter_cell he hw, fun w hw => ?_⟩
  by_contra hn
  obtain ⟨x, hx, heq⟩ := H.height_mem he w hn
  have hv := mul_right_cancel ((T.height x hx).symm.trans heq)
  apply hw z (Finset.mem_singleton_self z)
  apply T.kernel
  rw [MonoidHom.mem_ker, map_mul, map_inv, hv, inv_mul_cancel]

variable {P : InducedRegular.{u,v,w,t,e,l} F} {j : P.L.rows.regular} {n : P.Y}
  {Q : InducedRegular.{u,v,w',t,e',l'} F} {q : Q.L.rows.regular}

/-- The ordinary space of tests, weighted integral and distribution agree
simultaneously. The translated lift carries the central character, before
averaging, and transfer here is a map of distributions. -/
def Auxiliary.LiftAt (D : Auxiliary B) (j : B.Index) (z : D.C)
    (Q : InducedRegular.{u,v,w',t,e',l'} F) (q : Q.L.rows.regular) : Prop :=
  (⟨D.aux, D.ordinary, D.atCenter z (B.eval j)⟩ :
    Σ A : Tests.{u,v}, Ordinary A × Module.Dual ℂ A.Q) =
    ⟨Q.A, Q.R, (↑(D.χ z) : ℂ) • Q.L.T.dualMap (Q.B.eval q.val)⟩

variable {V : Set B.Index}

/-- Translate the finite matching row on orbital indices, before applying
the weighted form. -/
def AuxiliaryRows.translatedRow (R : AuxiliaryRows D p V) (j : R.m.regular) (z : D.C) :
    D.aux.Index →₀ ℂ :=
  ∑ i ∈ (R.m.coeff j).support,
    Finsupp.single ((R.z z).index i) (R.m.coeff j i * ((R.z z).factor i : ℂ))

theorem AuxiliaryRows.atCenter_row (R : AuxiliaryRows D p V) (j : R.m.regular) (z : D.C) :
    D.atCenter z (B.eval j.val) =
      Finsupp.linearCombination ℂ D.aux.eval (R.translatedRow j z) := by
  change D.translate z (D.lift (B.eval j.val)) = _
  rw [R.lift _ (eval_mem_geometric p j.val), OrbitalGerm.dualMap_eval R.transfer,
    map_sum, translatedRow, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, R.translate z _ (eval_mem_geometric R.p i), OrbitalTranslation.onDist_eval,
    smul_smul, Finsupp.linearCombination_single]

/-- Compare finitely supported coefficients in the common ordinary model. -/
theorem AuxiliaryRows.liftAt (R : AuxiliaryRows D p V) (j : R.m.regular) (z : D.C)
    (hq : Q.Comparison)
    (h : (⟨D.aux, D.ordinary, R.translatedRow j z⟩ :
        Σ A : Tests.{u,v}, Ordinary A × (A.Index →₀ ℂ)) =
      ⟨Q.A, Q.R, (↑(D.χ z) : ℂ) • Q.L.rows.coeff q⟩) : D.LiftAt j.val z Q q := by
  have he := congrArg (fun d : Σ A : Tests.{u,v}, Ordinary A × (A.Index →₀ ℂ) =>
    (⟨d.1, d.2.1, Finsupp.linearCombination ℂ d.1.eval d.2.2⟩ :
      Σ A : Tests.{u,v}, Ordinary A × Module.Dual ℂ A.Q)) h
  dsimp only at he
  rw [map_smul, ← R.atCenter_row] at he
  unfold Auxiliary.LiftAt
  rw [OrbitalGerm.dualMap_eval hq.transfer]
  exact he

theorem Auxiliary.LiftAt.eval [CharZero F] {j : B.Index} {z : D.C}
    (h : D.LiftAt j z Q q) (hq : Q.Comparison) :
    (↑(D.χ z) : ℂ)⁻¹ * D.ordinary.r (D.atCenter z (B.eval j)) = ∑ r, Q.transferTerm q r := by
  have he := congrArg (fun d : Σ A : Tests.{u,v}, Ordinary A × Module.Dual ℂ A.Q =>
    d.2.1.r d.2.2) h
  change D.ordinary.r (D.atCenter z (B.eval j)) = Q.R.r _ at he
  rw [he, map_smul, smul_eq_mul, inv_mul_cancel_left₀ (Units.ne_zero _)]
  exact (Q.toRegular hq).transferred_eval q

/-- The scalar at a node is independent of the particular finite
resolution used in its comparison. -/
theorem InducedRegular.raw_average (hp : P.Comparison) (j : P.L.rows.regular) (n : P.Y) :
    P.raw j n = (P.aux n).average (P.B.eval j.val) := by
  obtain ⟨V, hd, hr, he⟩ := hp.reduce j n
  exact he.trans (centralSum _ _ V hd _ hr).symm

/-- Use the transfer grouping for the auxiliary datum, retaining the
central character and the original choice of Haar volume. -/
theorem InducedRegular.center_of_transfer [CharZero F] (hp : P.Comparison) (hq : Q.Comparison)
    {p : P.B.Index → C} {H : AuxiliaryHeight (P.aux n) p} {c : (P.aux n).C}
    (h : H.UnitFiber j.val c) (hl : (P.aux n).LiftAt j.val c Q q)
    (hg : LieDescentRow.Groups W (Q.transferTerm q)) : P.CenterExpansion j n W := by
  have hd : (P.aux n).DisjointCells {c} := by
    intro x hx y hy hxy
    exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  refine ⟨{c}, hd, h.resolves, ?_, ?_⟩
  · exact (raw_average hp j n).trans (centralSum _ _ _ hd _ h.resolves)
  · exact hg.singleton c (fun z => (↑((P.aux n).χ z) : ℂ)⁻¹ *
      (P.aux n).ordinary.r ((P.aux n).atCenter z (P.B.eval j.val))) (hl.eval hq)

end Unramified
end Langlands.Endoscopy.Weighted
