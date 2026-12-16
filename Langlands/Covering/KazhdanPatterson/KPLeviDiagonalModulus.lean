import Langlands.Covering.KazhdanPatterson.KPLeviUpperPair
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry
import Langlands.Covering.KazhdanPatterson.KPSimpleLaurent
import Langlands.AllField.Group.GL.SingletonBlocks

/-! # Decomposition of the diagonal half modulus along a standard Levi -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.BlockShape Multiplicative Finset
open scoped NNReal

variable {r s : ℕ} (B : BlockShape r)
section Roots
variable {A : Type} [CommGroup A]

/-- Product of the positive root quotients of a tuple. -/
def kpUpperQuotients (x : Fin r → A) : A :=
  ∏ a, ∏ b, if a < b then x a / x b else 1

private theorem across (x : Fin r → A) (y : Fin s → A) :
    ∏ a, ∏ b, x a / y b = (∏ a, x a) ^ s / (∏ b, y b) ^ r := by
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow]

private theorem rectangular (x : Fin r → A) (i j : Fin B.length) :
    (∏ a, ∏ b, if B.index i a < B.index j b then x (B.index i a) / x (B.index j b) else 1) =
      (if i = j then kpUpperQuotients (fun a => x (B.index i a)) else 1) *
      (if i < j then (∏ a, x (B.index i a)) ^ B.size j / (∏ b, x (B.index j b)) ^ B.size i else 1) := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right h.ne,one_mul,ite_eq_left h,← across]
    exact prod_congr rfl fun a _ => prod_congr rfl fun b _ => ite_eq_left (B.index_lt_index_of_block_lt h a b)
  · rw [ite_eq_left rfl,ite_eq_right (lt_irrefl i),mul_one]
    exact prod_congr rfl fun a _ => prod_congr rfl fun b _ =>
      if_congr (Geometric.index_strictMono B i).lt_iff_lt rfl rfl
  · rw [ite_eq_right h.ne.symm,ite_eq_right h.not_gt,one_mul]
    exact prod_eq_one fun a _ => prod_eq_one fun b _ => ite_eq_right (B.index_lt_index_of_block_lt h b a).not_gt

theorem kpUpperQuotients_blocks (x : Fin r → A) :
    kpUpperQuotients x = (∏ i, kpUpperQuotients (fun a => x (B.index i a))) *
      ∏ i, ∏ j ∈ univ.filter (fun j => i < j),
        (∏ a, x (B.index i a)) ^ B.size j / (∏ b, x (B.index j b)) ^ B.size i := by
  rw [kpUpperQuotients,← B.indexEquiv.prod_comp,Fintype.prod_sigma,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  trans ∏ a, ∏ j, ∏ b, if B.index i a < B.index j b then x (B.index i a) / x (B.index j b) else 1
  · refine prod_congr rfl fun a _ => ?_
    rw [← B.indexEquiv.prod_comp,Fintype.prod_sigma]
    rfl
  · rw [prod_comm]
    simp_rw [rectangular,prod_mul_distrib]
    rw [prod_ite_eq (s := univ), ite_eq_left (mem_univ _),prod_filter]

end Roots

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "L" => LocalFieldData.ofInstances F

/-- Apply the positive square root to the product of root quotients. -/
def kpComplexHalf : ℝ≥0ˣ →* ℂ := Complex.ofRealHom.toMonoidHom.comp
  ((NNReal.toRealHom.toMonoidHom.comp NNReal.sqrtHom.toMonoidHom).comp (Units.coeHom ℝ≥0))

theorem kpDiagonalHalfModulus_eq_upperQuotients (t : Fin r → Fˣ) :
    (kpDiagonalHalfModulus F t : ℂ) = kpComplexHalf (kpUpperQuotients (fun i => (L).normalizedAbsUnits (t i))) := by
  rw [kpDiagonalHalfModulus_eq_sqrt_leviModulus, (L).leviModulus_singletonLevi]
  unfold kpUpperQuotients
  simp_rw [prod_filter]
  rfl

theorem kpDiagonalHalfModulus_blocks (t : Fin r → Fˣ) :
    (kpDiagonalHalfModulus F t : ℂ) =
      (∏ i, (kpDiagonalHalfModulus F (fun a => t (B.index i a)) : ℂ)) *
      ((L).leviHalfModulus B (fun i => diagonalUnits (fun a => t (B.index i a))) : ℂ) := by
  simp_rw [kpDiagonalHalfModulus_eq_upperQuotients]
  rw [kpUpperQuotients_blocks B,map_mul,map_prod]
  congr 1
  rw [(L).leviHalfModulus_apply, (L).leviModulus_apply]
  apply congrArg kpComplexHalf
  have hd (i : Fin B.length) :
      (L).determinantNorm (B.size i) (diagonalUnits (fun a => t (B.index i a))) =
        ∏ a, (L).normalizedAbsUnits (t (B.index i a)) := by
    change (L).normalizedAbsUnits (determinant (diagonalUnits (fun a => t (B.index i a)))) = _
    rw [determinant_diagonalUnits,diagonalDeterminant_apply,map_prod]
  simp_rw [hd]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpRestrictSingle (i : Fin B.length) (j : Fin (B.size i)) (a : Fˣ) (k : Fin B.length) :
    (fun b => (Pi.mulSingle (B.index i j) a : Fin r → Fˣ) (B.index k b)) =
      (Pi.mulSingle i (Pi.mulSingle j a) : ∀ l, Fin (B.size l) → Fˣ) k := by
  by_cases h : k = i
  · subst k
    rw [Pi.mulSingle_eq_same]
    funext b
    by_cases hb : b = j
    · subst b; simp
    · rw [Pi.mulSingle_eq_of_ne hb,Pi.mulSingle_eq_of_ne ((B.index i).injective.ne hb)]
  · rw [Pi.mulSingle_eq_of_ne h]
    funext b
    exact Pi.mulSingle_eq_of_ne (fun he => h (congrArg Sigma.fst (B.indexEquiv.injective he))) _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpLeviBlockSingle (i : Fin B.length) (j : Fin (B.size i)) (a : Fˣ) :
    leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j a)) =
      fun k => diagonalUnits (fun b => (Pi.mulSingle (B.index i j) a : Fin r → Fˣ) (B.index k b)) := by
  funext k
  rw [kpRestrictSingle]
  change (Pi.mulSingle i (diagonalUnits (Pi.mulSingle j a)) : B.Levi F) k = _
  by_cases h : k = i
  · subst k; simp
  · simp [Pi.mulSingle_eq_of_ne h]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpAmbientBlockSingle (i : Fin B.length) (j : Fin (B.size i)) (a : Fˣ) :
    B.leviEmbedding F (leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j a))) =
      diagonalUnits (Pi.mulSingle (B.index i j) a) := by
  rw [kpLeviBlockSingle,leviEmbedding_restrict_diagonal]

theorem kpDiagonalHalfModulus_single (i : Fin B.length) (j : Fin (B.size i)) (a : Fˣ) :
    (kpDiagonalHalfModulus F (Pi.mulSingle (B.index i j) a) : ℂ) =
      (kpDiagonalHalfModulus F (Pi.mulSingle j a) : ℂ) *
        ((L).leviHalfModulus B (leviBlockInclusion B i (diagonalUnits (Pi.mulSingle j a))) : ℂ) := by
  rw [kpDiagonalHalfModulus_blocks B,← kpLeviBlockSingle,prod_eq_single_of_mem i (mem_univ _)]
  · rw [kpRestrictSingle,Pi.mulSingle_eq_same]
  · intro k _ hk
    rw [kpRestrictSingle,Pi.mulSingle_eq_of_ne hk]
    simp [kpDiagonalHalfModulus]

variable {G Z : Type} [Group G] [Group Z] (M : CoverSphericalModel (ValuativeRel.valuation F) r G Z)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpBasisDiagonal (u : Fˣ) (n : ℕ) (j : Fin (r+1)) :
    uniformizerDiagonal u (toAdd (kpLatticeBasis j)) ^ n = Pi.mulSingle j (u ^ n) := by
  funext i
  by_cases h : i = j
  · subst i; simp [uniformizerDiagonal,kpLatticeBasis]
  · simp [uniformizerDiagonal,kpLatticeBasis,Pi.mulSingle_eq_of_ne h,Pi.single_eq_of_ne h]

theorem CoverSphericalModel.latticeModulus_basis (j : Fin (r+1)) :
    (M.latticeModulus (kpLatticeBasis j) : ℂ) =
      (kpDiagonalHalfModulus F (Pi.mulSingle j (M.ϖ ^ M.n)) : ℂ) := by
  rw [M.latticeModulus_eq_diagonal (ord_eq_one_of_isUniformizingElement M.hϖ),kpBasisDiagonal]

end Langlands.KazhdanPatterson
