import Langlands.Endoscopy.Classification.LocalArthurPlaneProof
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Parameters and packet characters of the unitary line -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace Index
variable (E : Quadratic W)

/-- The trivial one-dimensional parameter for the norm-one torus. -/
def trivialUnitaryLine : (unitary E 1).Param := by
  let ψ : AHom nonarchimedean E.val.ker 1 := 1
  have he : aWeil ψ = fun _ => 1 := rfl
  have ha : IsA ψ := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [he]
      intro w
      rw [Units.val_one, Matrix.toLin'_one]
      exact Module.End.isSemisimple_id
    · rw [he]
      exact continuous_const
    · intro i j
      exact ⟨MvPolynomial.C ((1 : Matrix (Fin 1) (Fin 1) ℂ) i j), fun _ _ => by rw [MvPolynomial.eval_C]; rfl⟩
    · rw [he, BoundedOnWeil, Set.range_const, closure_singleton]
      exact isCompact_singleton
  let ρ : ARep nonarchimedean E.val.ker 1 := ⟨ψ,ha⟩
  refine ⟨aClassOf ρ,ρ,rfl,?_⟩
  change HasParity (quadraticAction E) ψ ((-1 : ℂ) ^ (1 - 1 : ℕ))
  rw [Nat.sub_self, pow_zero]
  refine ⟨Or.inl rfl, Matrix.toBilin' (1 : Matrix (Fin 1) (Fin 1) ℂ), ⟨?_,?_⟩,?_⟩
  · exact LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp)
  · intro g x y
    simp [ψ]
  · intro x y
    simp [ψ, Matrix.toBilin'_apply, mul_comm]

/-- The only entry is the determinant, which is trivial as a character of
`SL₂(ℂ)` since that group is perfect. -/
theorem trivial_on_line (ρ : SL₂ →* ComplexGL 1) (g : SL₂) : ρ g = 1 := by
  have hg : g ∈ commutator SL₂ := by
    rw [Matrix.SL2.commutator_eq_top (a := (2 : ℂ)) (by norm_num) (by norm_num)]
    exact Subgroup.mem_top _
  have h : Matrix.GeneralLinearGroup.det (ρ g) = 1 :=
    Abelianization.commutator_subset_ker (Matrix.GeneralLinearGroup.det.comp ρ) hg
  have d := congrArg Units.val h
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one, Units.val_one] at d
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simpa using d

/-- Both special linear factors act trivially on any unitary line parameter. -/
theorem unitaryLine_swap (ψ : (unitary E 1).Param) :
    (unitary E 1).Tempered ψ ∧ swapClass ψ.val = ψ.val ∧ (unitary E 1).CoTempered ψ := by
  obtain ⟨ρ,eq,_⟩ := ψ.property
  change ARep nonarchimedean E.val.ker 1 at ρ
  have ha (a : SL₂) : ρ.val (1,a) = 1 :=
    trivial_on_line (ρ.val.comp (MonoidHom.inr _ _)) a
  have hd (d : SL₂) : ρ.val ((1,d),1) = 1 :=
    trivial_on_line (ρ.val.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))) d
  have factor (w : E.val.ker) (d a : SL₂) : ρ.val ((w,d),a) = ρ.val ((w,1),1) := by
    calc
      _ = ρ.val (((w,1),1) * ((1,d),1) * (1,a)) := by simp
      _ = _ := by rw [map_mul, map_mul, ha, hd, mul_one, mul_one]
  have ht : (unitary E 1).Tempered ψ := ⟨ρ,eq,ha⟩
  have hs : swapClass ψ.val = ψ.val := by
    rw [← eq]
    change aClassOf (swapRep ρ) = aClassOf ρ
    apply congrArg aClassOf
    apply Subtype.ext
    apply MonoidHom.ext
    rintro ⟨⟨w,d⟩,a⟩
    exact (factor w a d).trans (factor w d a).symm
  exact ⟨ht,hs,ψ,ht,hs⟩
end Index

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) {x : Key K}

/-- There is a single good occurrence in standard degree one. -/
theorem one_block (h : x.G.degree = 1) :
    (B.P x).bad = 0 ∧ Fintype.card (B.P x).I = 1 := by
  have hd := (B.degree x).trans h
  unfold ECR.Catalog.dimension at hd
  have pos (c : B.C.Block) : 0 < B.C.dim c := Nat.mul_pos (B.C.lPos c) (B.C.arthurPos c)
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero (show (B.P x).blocks ≠ 0 by
    intro he
    simp [he] at hd)
  obtain ⟨M,hM⟩ := Multiset.exists_cons_of_mem hb
  rw [hM, Multiset.map_cons, Multiset.sum_cons] at hd
  have := pos b
  have hs : (M.map B.C.dim).sum = 0 := by omega
  rw [Multiset.sum_eq_zero_iff] at hs
  have hz : M = 0 := Multiset.eq_zero_of_forall_notMem fun c hc =>
    (pos c).ne' (hs _ (Multiset.mem_map_of_mem _ hc))
  rw [hz] at hM
  obtain ⟨hbad,hcard,_⟩ := B.single_block (P := B.P x) (b := b) hM
  exact ⟨hbad,hcard⟩

/-- The full component quotient is killed by the central vector. -/
theorem one_central (h : x.G.degree = 1) (s : A (B.P x).I) :
    (B.P x).family.centralRelations.mkQ s = 0 := by
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp (B.one_block h).2
  have bit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases bit (s j) with he | he
  · have h0 : s = 0 := by funext i; rw [hj i,he]; rfl
    rw [h0,map_zero]
  · have h1 : s = z _ := by funext i; rw [hj i,he]; rfl
    rw [h1,(B.P x).family.central_zero]

/-- Pairing bijectivity determines the size of the packet and the entire
subgroup-normalized distribution, for all representatives and tests. -/
theorem one_character (h : x.G.degree = 1) (bij : B.PairingBijection x) :
    ∃ j : (B.packet x).Occ, (∀ k, k = j) ∧ (B.packet x).pairing j = 1 ∧
      ∀ s f, B.pointDistribution (B.P x) (B.packet x) s f =
        B.S.theta (B.P x).group ((B.packet x).label j) f := by
  obtain ⟨j,hj⟩ := bij.2 1
  have uniq (k : (B.packet x).Occ) : k = j := by
    apply bij.1
    rw [hj]
    ext a
    obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective a
    rw [B.one_central h, AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
  have hi : B.pointIndex (B.P x).group = 1 := by
    rw [pointIndex, B.components _ (by rw [B.group_eq,h]; decide), B.kind, B.group_eq]
    generalize x.G = G at h ⊢
    cases G <;> simp [Index.degree,Index.kind,ECR.Kind.index] at h ⊢
  refine ⟨j,uniq,hj,fun s f => ?_⟩
  rw [B.pointDistribution_eq _ (B.one_central h),hi,Nat.cast_one,inv_one,one_mul,rawTrace]
  exact Fintype.sum_eq_single j (fun k hk => (hk (uniq k)).elim)

end PacketTable
end Langlands.Endoscopy.Classification
