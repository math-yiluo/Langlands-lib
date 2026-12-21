import Langlands.Stabilization.Coefficient.EvenGLDatum
import Langlands.Stabilization.Coefficient.EvenGLFixedProof
import Langlands.Endoscopy.Data.SL2EllipticTorus

/-! # The split endoscopic datum for the pinned involution in even dimension -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Shimura.KottwitzDual Matrix

namespace EvenGLDatumProof

variable {W : Type*} [Group W] [TopologicalSpace W] {n : ℕ}

/-! ### The centralizer of the swap -/

private theorem continuous_twist (n : ℕ) : Continuous (twist n ℂ) := by
  have ht : Continuous (transposeInv n ℂ) := by
    rw [Units.continuous_iff]
    exact ⟨continuous_matrix fun i j => (Units.continuous_val.comp continuous_inv).matrix_elem j i,
      continuous_matrix fun i j => Units.continuous_val.matrix_elem j i⟩
  exact (continuous_const.mul ht).mul continuous_const

private theorem semisimple_swap (n : ℕ) :
    Module.End.IsSemisimple (Matrix.toLin' (Doubling.swap n).val) := by
  have h : Doubling.swap n * Doubling.swap n = 1 := mul_inv_cancel (Doubling.swap n)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : ℂ) (by norm_num : ((2 : ℕ) : ℂ) ≠ 0)
      one_ne_zero).squarefree
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one, sq,
    Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Units.val_mul, h, Units.val_one,
    Matrix.toLin'_one]
  exact sub_self _

private theorem swap_commutes {θ : ComplexGL n ≃* ComplexGL n} (hi : Function.Involutive θ)
    (x : ComplexGL n) : Doubling.swap n * Doubling.graph θ x =
      Doubling.graph θ x * Doubling.swap n ↔ θ x = x := by
  rw [← mul_inv_eq_iff_eq_mul, Doubling.graph_conj hi, (Doubling.graph_injective θ).eq_iff]

/-- A connected centralizer in the dual and the constant matrix section suffice
for the full centralizer to define the endoscopic extension. -/
private theorem centralizer_datum (L : TwistedMatrixLGroup W)
    (hs : Module.End.IsSemisimple (Matrix.toLin' L.twist.val))
    (hconn : IsConnected {g | g ∈ L.dual ∧ L.twist * g = g * L.twist})
    (hsplit : ∀ w, (1, w) ∈ L.group) :
    ∃ D : EndoscopicDatum L 1, D.s = L.twist ∧ D.cocycle = 1 ∧
      ∀ g w, (g, w) ∈ D.group ↔ (g, w) ∈ L.group ∧ L.twist * g = g * L.twist := by
  let H := L.group ⊓ (Subgroup.centralizer {L.twist}).comap (MonoidHom.fst _ W)
  have mem (g w) : (g, w) ∈ H ↔ (g, w) ∈ L.group ∧ L.twist * g = g * L.twist := by
    simp [H, Subgroup.mem_centralizer_iff]
  refine ⟨{ group := H
            le := inf_le_left
            isClosed := ?_
            s := L.twist
            s_mem := by rw [mul_inv_cancel]; exact L.dual.one_mem
            semisimple := hs
            dual_eq := ?_
            split := ?_
            cocycle := 1
            isCocycle := SL2EllipticTorus.isCocycle_one _
            cohomologous := SL2EllipticTorus.cohomologous_one _
            conj := ?_ }, rfl, rfl, mem⟩
  · have he : {x : L.group | x.val ∈ H} =
        {x : L.group | L.twist * x.val.1 = x.val.1 * L.twist} := by
      ext x
      exact (mem x.val.1 x.val.2).trans (and_iff_right x.property)
    rw [he]
    exact isClosed_eq (continuous_const.mul continuous_subtype_val.fst)
      (continuous_subtype_val.fst.mul continuous_const)
  · have he : {g | MonoidHom.inl (ComplexGL L.n) W g ∈ H} =
        {g | g ∈ L.dual ∧ L.twist * g = g * L.twist} := Set.ext fun g => mem g 1
    rw [he]
    exact Set.Subset.antisymm (hconn.isPreconnected.subset_connectedComponentIn
      ⟨L.dual.one_mem, by simp⟩ Set.Subset.rfl) (connectedComponentIn_subset _ _)
  · exact ⟨MonoidHom.inr _ _, continuous_const.prodMk continuous_id,
      fun w => ⟨(mem 1 w).mpr ⟨hsplit w, by simp⟩, rfl⟩⟩
  · rintro ⟨g, w⟩ hx
    have he := ((mem g w).mp hx).2
    refine Prod.ext ?_ ?_
    · change L.twist * g * L.twist⁻¹ = 1 * g
      rw [he, mul_inv_cancel_right, one_mul]
    · change 1 * w * (1 : W)⁻¹ = 1 * w
      simp

private theorem exists_pinned (W : Type*) [Group W] [TopologicalSpace W]
    (hGL : ConnectedSpace (ComplexGL n))
    (hfix : ∀ x : ComplexGL n, twist n ℂ x = x ↔ x ∈ pinnedSymplectic n)
    (hSp : IsConnected (pinnedSymplectic n)) :
    ∃ R : SimpleTwist W n, IsPinnedGL R := by
  let θ : ComplexGL n ≃* ComplexGL n :=
    { twist n ℂ with invFun := twist n ℂ, left_inv := twist_twist n ℂ,
                     right_inv := twist_twist n ℂ }
  have hc : Continuous θ := continuous_twist n
  have hi : Function.Involutive θ := twist_twist n ℂ
  let B : MatrixLGroup W := ⟨n, ⊤, by simpa using (isConnected_univ (α := ComplexGL n))⟩
  have hB : ∀ x ∈ B.group, (θ x.1, x.2) ∈ B.group := fun _ _ => Subgroup.mem_top _
  let L := Doubling.double B θ hc hi hB
  have mem (g : ComplexGL (n + n)) (w : W) :
      (g, w) ∈ L.group ↔ ∃ x, Doubling.graph θ x = g := by
    refine (Doubling.mem_extension B θ g w).trans ?_
    exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, Subgroup.mem_top _, h⟩⟩
  have he : {g | g ∈ L.dual ∧ L.twist * g = g * L.twist} =
      Doubling.graph θ '' pinnedSymplectic n := by
    apply Set.ext
    intro g
    refine (and_congr_left' (mem g 1)).trans ?_
    constructor
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hfix x).mp ((swap_commutes hi x).mp hx), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (swap_commutes hi x).mpr ((hfix x).mpr hx)⟩
  obtain ⟨D, hs, ha, hD⟩ := centralizer_datum L (semisimple_swap n)
    (he.symm ▸ hSp.image _ (Doubling.continuous_graph hc).continuousOn)
    (fun w => (mem 1 w).mpr ⟨1, map_one _⟩)
  refine ⟨⟨⊤, B.connected, θ, hc, hi, hB, D, hs, ha, ?_⟩, rfl, fun _ => rfl⟩
  intro g w
  refine (hD g w).trans ((and_congr_left' (mem g w)).trans ?_)
  constructor
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, Subgroup.mem_top _, (swap_commutes hi x).mp hx, rfl⟩
  · rintro ⟨x, _, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, (swap_commutes hi x).mpr hx⟩

/-! ### Centres of the split extensions -/

private theorem twist_scalar (z : ℂˣ) :
    twist n ℂ (GeneralLinearGroup.scalar (Fin n) z) = GeneralLinearGroup.scalar (Fin n) z⁻¹ := by
  have he : transposeInv n ℂ (GeneralLinearGroup.scalar (Fin n) z) =
      GeneralLinearGroup.scalar (Fin n) z⁻¹ := by
    apply Units.ext
    rw [transposeInv_val, ← map_inv, GeneralLinearGroup.coe_scalar]
    simp [Matrix.scalar_apply]
  rw [twist_apply, he, ← GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]

private theorem scalar_neg_one (n : ℕ) :
    GeneralLinearGroup.scalar (Fin n) (-1 : ℂˣ) = -1 := by
  apply Units.ext
  rw [GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one, map_neg, map_one]
  rfl

private theorem continuous_scalar (n : ℕ) :
    Continuous (GeneralLinearGroup.scalar (Fin n) (R := ℂ)) := by
  apply Units.continuous_map
  exact (continuous_pi fun _ => continuous_id).matrix_diagonal

private theorem unit_square (z : ℂˣ) : ∃ t : ℂˣ, t * t = z := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq z.val zero_lt_two
  rw [sq] at ht
  have hn : t ≠ 0 := fun h => z.ne_zero (by rw [← ht, h, zero_mul])
  exact ⟨Units.mk0 t hn, Units.ext ht⟩

omit [TopologicalSpace W] in
/-- If the matrix coordinate of every lift belongs to the kernel, testing
centrality on the kernel already tests it on all lifts. -/
private theorem split_centre {m : ℕ} (B : Subgroup (ComplexGL m × W))
    (hs : ∀ g w, (g, w) ∈ B → (g, (1 : W)) ∈ B) :
    Subgroup.centralizer (B.comap (MonoidHom.inl _ W) : Set (ComplexGL m)) =
      (Subgroup.centralizer (B : Set _)).comap (MonoidHom.inl _ W) := by
  ext g
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · rintro h ⟨x, w⟩ hx
    exact Prod.ext (h x (hs x w hx)) (by change w * 1 = 1 * w; simp)
  · intro h x hx
    exact congrArg Prod.fst (h (x, 1) hx)

private theorem neutral_eq {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : Subgroup A) [ConnectedSpace U] : neutral U = U := by
  ext x
  constructor
  · rintro ⟨u, _, rfl⟩
    exact u.property
  · intro hx
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change (⟨x, hx⟩ : U) ∈ connectedComponent 1
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _

variable (R : SimpleTwist W n) (hR : IsPinnedGL R)

include hR

private theorem mem_ambient (g : ComplexGL (n + n)) (w : W) :
    (g, w) ∈ R.L.group ↔ ∃ x, Doubling.graph R.θ x = g := by
  refine (Doubling.mem_extension (⟨n, R.base, R.connected⟩ : MatrixLGroup W) R.θ g w).trans ?_
  have hb (x : ComplexGL n) : (x, w) ∈ R.base := by rw [hR.1]; exact Subgroup.mem_top _
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, hb x, h⟩⟩

private theorem mem_endoscopic (g : ComplexGL (n + n)) (w : W) :
    (g, w) ∈ R.D.group ↔ ∃ x, R.θ x = x ∧ Doubling.graph R.θ x = g := by
  refine (R.fixed g w).trans ?_
  simp [hR.1]

private theorem ambient_centre : center R.L.toMatrixLGroup = fixedG R.L := by
  exact congrArg (R.L.dual ⊓ ·) (split_centre R.L.group fun g w hg =>
    (mem_ambient R hR g 1).mpr ((mem_ambient R hR g w).mp hg))

private theorem endoscopic_centre : centreH R.D = fixedH R.D := by
  exact congrArg (R.D.dual ⊓ ·) (split_centre R.D.group fun g w hg =>
    (mem_endoscopic R hR g 1).mpr ((mem_endoscopic R hR g w).mp hg))

private theorem mem_dual (g : ComplexGL (n + n)) :
    g ∈ R.D.dual ↔ g ∈ R.L.dual ∧ Doubling.swap n * g = g * Doubling.swap n := by
  refine (mem_endoscopic R hR g 1).trans ?_
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(mem_ambient R hR _ 1).mpr ⟨x, rfl⟩, (swap_commutes R.involutive x).mpr hx⟩
  · rintro ⟨hg, h⟩
    obtain ⟨x, rfl⟩ := (mem_ambient R hR g 1).mp hg
    exact ⟨x, (swap_commutes R.involutive x).mp h, rfl⟩

private theorem scalar_mem (z : ℂˣ) :
    Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) z) ∈ fixedG R.L := by
  rw [← ambient_centre R hR]
  refine ⟨(mem_ambient R hR _ 1).mpr ⟨_, rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro y hy
  obtain ⟨x, rfl⟩ := (mem_ambient R hR y 1).mp hy
  exact (map_mul _ _ _).symm.trans ((congrArg (Doubling.graph R.θ)
    (GeneralLinearGroup.scalar_commute z x).symm).trans (map_mul _ _ _))

variable (hfix : ∀ x : ComplexGL n, twist n ℂ x = x ↔ x ∈ pinnedSymplectic n)
    (hcent : ∀ x : ComplexGL n, x ∈ Subgroup.centralizer (pinnedSymplectic n) ↔
      ∃ z : ℂˣ, x = GeneralLinearGroup.scalar (Fin n) z)

include hfix hcent

/-- It suffices to commute with the smaller dual group to force scalarity. -/
private theorem scalar_of_commute {g : ComplexGL (n + n)} (hg : g ∈ R.L.dual)
    (hc : g ∈ Subgroup.centralizer (SetLike.coe R.D.dual)) :
    ∃ z : ℂˣ, g = Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) z) := by
  obtain ⟨x, rfl⟩ := (mem_ambient R hR g 1).mp hg
  have hx : x ∈ Subgroup.centralizer (pinnedSymplectic n) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    have hy' : Doubling.graph R.θ y ∈ R.D.dual := (mem_endoscopic R hR _ 1).mpr
      ⟨y, (hR.2 y).trans ((hfix y).mpr hy), rfl⟩
    apply Doubling.graph_injective R.θ
    rw [map_mul, map_mul]
    exact Subgroup.mem_centralizer_iff.mp hc _ hy'
  obtain ⟨z, rfl⟩ := (hcent x).mp hx
  exact ⟨z, rfl⟩

private theorem fixedG_iff (g : ComplexGL (n + n)) :
    g ∈ fixedG R.L ↔ ∃ z : ℂˣ, g = Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) z) := by
  constructor
  · rw [← ambient_centre R hR]
    intro hg
    exact scalar_of_commute R hR hfix hcent hg.1 (Subgroup.centralizer_le R.D.dual_le hg.2)
  · rintro ⟨z, rfl⟩
    exact scalar_mem R hR z

private theorem fixedH_eq : fixedH R.D = fixedG R.L ⊓ R.D.dual := by
  rw [← endoscopic_centre R hR]
  apply le_antisymm
  · intro g hg
    obtain ⟨z, rfl⟩ := scalar_of_commute R hR hfix hcent (R.D.dual_le hg.1) hg.2
    exact ⟨scalar_mem R hR z, hg.1⟩
  · rw [← ambient_centre R hR]
    exact fun _ hg => ⟨hg.2, Subgroup.centralizer_le R.D.dual_le hg.1.2⟩

private theorem fixedH_iff (hn : 0 < n) (g : ComplexGL (n + n)) :
    g ∈ fixedH R.D ↔ g = 1 ∨ g = Doubling.graph R.θ (-1) := by
  rw [fixedH_eq R hR hfix hcent]
  constructor
  · rintro ⟨hg, hg'⟩
    obtain ⟨z, rfl⟩ := (fixedG_iff R hR hfix hcent g).mp hg
    have hθ := (swap_commutes R.involutive _).mp ((mem_dual R hR _).mp hg').2
    rw [hR.2, twist_scalar] at hθ
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hz : z⁻¹ = z := Units.ext (Matrix.scalar_inj.mp (congrArg Units.val hθ))
    rcases (Units.inv_eq_self_iff z).mp hz with rfl | rfl
    · left; rw [map_one, map_one]
    · right; rw [scalar_neg_one]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [← scalar_neg_one]
      refine ⟨scalar_mem R hR _, (mem_endoscopic R hR _ 1).mpr ⟨_, ?_, rfl⟩⟩
      rw [hR.2, twist_scalar, inv_neg_one]

/-! ### Automorphisms and the two quotients -/

omit hR hfix hcent in
private theorem graph_commutator (x y : ComplexGL n) :
    Doubling.graph R.θ x * Doubling.swap n * (Doubling.graph R.θ x)⁻¹ =
      Doubling.graph R.θ y * Doubling.swap n ↔ x * (R.θ x)⁻¹ = y := by
  rw [← mul_inv_eq_iff_eq_mul, mul_assoc (Doubling.graph R.θ x) (Doubling.swap n),
    mul_assoc, ← map_inv, Doubling.graph_conj R.involutive, ← map_mul,
    (Doubling.graph_injective R.θ).eq_iff, map_inv]

omit hfix hcent in
private theorem scalar_outKernel (z : ℂˣ) :
    Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) z) ∈ R.D.outKernel := by
  have hz := scalar_mem R hR z
  have hz' := hz
  rw [← ambient_centre R hR] at hz'
  refine ⟨⟨hz.1, Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.centralizer_le_normalizer _
      (Subgroup.centralizer_le R.D.le hz.2)), _, (center R.L.toMatrixLGroup).mul_mem hz' hz', ?_⟩,
    1, R.D.dual.one_mem, ?_⟩
  · rw [R.element]
    let a := GeneralLinearGroup.scalar (Fin n) z
    refine ((graph_commutator R a (a * a)).mpr ?_).trans
      (congrArg (· * Doubling.swap n) (map_mul (Doubling.graph R.θ) a a))
    unfold a
    rw [hR.2, twist_scalar, map_inv, inv_inv]
  · intro y hy
    rw [one_mul, inv_one, mul_one, ← Subgroup.mem_centralizer_iff.mp hz'.2 _ (R.D.dual_le hy)]
    exact mul_inv_cancel_right _ _

private theorem fixedG_le_kernel : fixedG R.L ≤ R.D.outKernel := by
  intro g hg
  obtain ⟨z, rfl⟩ := (fixedG_iff R hR hfix hcent g).mp hg
  exact scalar_outKernel R hR z

/-- Taking the square root of the scalar commutator removes the similitude factor. -/
private theorem factor_aut (g : ComplexGL (n + n)) (hg : g ∈ R.D.aut) :
    ∃ u ∈ fixedG R.L, ∃ h ∈ R.D.dual, u * h = g := by
  obtain ⟨x, rfl⟩ := (mem_ambient R hR g 1).mp hg.1
  obtain ⟨c, hc, he⟩ := hg.2.2
  rw [ambient_centre R hR] at hc
  obtain ⟨z, rfl⟩ := (fixedG_iff R hR hfix hcent c).mp hc
  rw [R.element] at he
  have hx := mul_inv_eq_iff_eq_mul.mp ((graph_commutator R _ _).mp he)
  obtain ⟨t, rfl⟩ := unit_square z
  rw [map_mul, mul_assoc] at hx
  let a := GeneralLinearGroup.scalar (Fin n) t
  have hθ : R.θ (a * R.θ x) = a * R.θ x := by
    rw [map_mul, R.involutive, hR.2 a, twist_scalar, map_inv]
    exact inv_mul_eq_iff_eq_mul.mpr hx
  refine ⟨_, scalar_mem R hR t, _, (mem_endoscopic R hR _ 1).mpr ⟨_, hθ, rfl⟩, ?_⟩
  exact (map_mul (Doubling.graph R.θ) a (a * R.θ x)).symm.trans
    (congrArg (Doubling.graph R.θ) hx.symm)

private theorem connected_fixedG : ConnectedSpace (fixedG R.L) := by
  have he : SetLike.coe (fixedG R.L) = Set.range (fun z : ℂˣ =>
      Doubling.graph R.θ (GeneralLinearGroup.scalar (Fin n) z)) := by
    ext g
    exact (fixedG_iff R hR hfix hcent g).trans (exists_congr fun z => eq_comm)
  apply isConnected_iff_connectedSpace.mp
  rw [he]
  exact isConnected_range ((Doubling.continuous_graph R.continuous).comp (continuous_scalar n))

private theorem central_surj : Function.Surjective (centralMap R.D) := by
  intro q
  obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨u, hu, h, hh, rfl⟩ := factor_aut R hR hfix hcent g hg
  have hu' := R.D.outKernel_le_aut (fixedG_le_kernel R hR hfix hcent hu)
  rw [← ambient_centre R hR] at hu
  refine ⟨⟨u, hu, hu'⟩, QuotientGroup.eq.mpr ?_⟩
  change u⁻¹ * (u * h) ∈ R.D.dual
  rwa [inv_mul_cancel_left]

omit hR hfix hcent in
private theorem continuous_centralMap : Continuous (centralMap R.D) :=
  QuotientGroup.continuous_mk.comp (continuous_subtype_val.subtype_mk _)

private theorem geometry : SimpleGeometry R := by
  have hU := connected_fixedG R hR hfix hcent
  have hV := fixedH_eq R hR hfix hcent
  have hVU : fixedH R.D ≤ fixedG R.L := hV.le.trans inf_le_left
  have hK := fixedG_le_kernel R hR hfix hcent
  have hA := hK.trans R.D.outKernel_le_aut
  have hprod : R.D.aut = R.D.dual ⊔ fixedG R.L := by
    refine le_antisymm ?_ (sup_le R.D.dual_le_aut hA)
    intro g hg
    obtain ⟨u, hu, h, hh, rfl⟩ := factor_aut R hR hfix hcent g hg
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hu) (Subgroup.mem_sup_left hh)
  have hlifts : centralLifts R.D = fixedG R.L := by
    rw [centralLifts, ambient_centre R hR, inf_eq_left.mpr hA]
  have hC : ConnectedSpace (centralLifts R.D) := hlifts.symm ▸ hU
  refine ⟨?_, hU, ?_, ?_, hprod, ?_,
    (central_surj R hR hfix hcent).connectedSpace (continuous_centralMap R),
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk⟩
  · intro g hg
    have h := connectedComponentIn_subset _ _ hg
    rw [ambient_centre R hR]
    exact hVU ⟨h.1, Subgroup.mem_centralizer_iff.mpr fun x hx => (h.2 x hx).symm⟩
  · rw [hV, kappaG, neutral_eq]
    ext g
    rw [Subgroup.mem_inf, Subgroup.mem_inf]
    refine and_congr_right fun hg => ?_
    have hc : g ∈ Subgroup.centralizer {R.L.twist} ↔ R.L.twist * g = g * R.L.twist := by
      simp [Subgroup.mem_centralizer_iff]
    exact (mem_dual R hR g).trans ((and_iff_right hg.1).trans hc.symm)
  · rw [overlap, neutral_eq, endoscopic_centre R hR, inf_eq_right.mpr hVU]
  · exact le_antisymm R.D.outKernel_le_aut (hprod.le.trans (sup_le R.D.dual_le_outKernel hK))

end EvenGLDatumProof

open EvenGLDatumProof

/-- In positive even dimension the pinned twist yields a simple elliptic datum
with symplectic dual, scalar ambient centre and two-element endoscopic centre. -/
theorem evenGLDatum : EvenGLDatumStatement := by
  intro F _ _ n hn he
  obtain ⟨hGL, hfix, hSp, hcent⟩ := evenGLFixed n hn he
  refine ⟨exists_pinned _ hGL hfix hSp, ?_⟩
  intro R hR
  refine ⟨?_, geometry R hR hfix hcent, ambient_centre R hR, endoscopic_centre R hR,
    fixedG_iff R hR hfix hcent, fixedH_iff R hR hfix hcent hn⟩
  intro g σ
  refine (mem_endoscopic R hR g σ).trans (exists_congr fun x => and_congr_left' ?_)
  rw [hR.2, hfix]

end Langlands.Stabilization.Coefficient
