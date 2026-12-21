import Langlands.Endoscopy.Weighted.SubgroupExp
import Langlands.Endoscopy.Weighted.TorusExponentialProof
import Langlands.Endoscopy.Weighted.CoverTorusMeasures
import Langlands.GroupScheme.Torus.CocharacterDatum

/-! # Exponential on small open subgroups of tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology NormedSpace
open scoped CategoryTheory.MonObj ValuativeRel Matrix

namespace Langlands.Endoscopy.Weighted.RationalLie

open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField LocalExp
open Langlands.AlgebraicGeometry.PointTopology

universe u

attribute [local instance] actualDescentPointTop descentPointGroup actualDescentLieTop
  actualDescentLieContinuousAdd

namespace TorusChart

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

open private TorusExponential.character_limits TorusExponential.differential_action
  TorusExponential.point_action TorusExponential.exp_iff TorusExponential.radius_of_hasSum
  TorusExponential.embedding from Langlands.Endoscopy.Weighted.TorusExponentialProof
open TorusExponential

private theorem all_open {A S : Type*} [AddCommGroup A] [Module.Finite ℤ A]
    [TopologicalSpace S] (P : S → A → Prop) (ho : ∀ i, IsOpen {s | P s i})
    (hz : ∀ s, P s 0) (hs : ∀ s x y, P s x → P s y → P s (x-y)) :
    IsOpen {s | ∀ i, P s i} := by
  obtain ⟨t,ht⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
  have he : {s | ∀ i, P s i} = ⋂ i : ↥t, {s | P s i.val} := by
    ext s
    rw [Set.mem_ofPred, Set.mem_iInter]
    refine ⟨fun h i => h i, fun h i => ?_⟩
    let B : AddSubgroup A := AddSubgroup.ofSub {x | P s x} ⟨0, hz s⟩
      (fun x hx y hy => by rw [← sub_eq_add_neg]; exact hs s x y hx hy)
    have hb : ⊤ ≤ AddSubgroup.toIntSubmodule B := by
      rw [← ht]
      exact Submodule.span_le.mpr fun x hx => h ⟨x,hx⟩
    exact hb (show i ∈ (⊤ : Submodule ℤ A) from trivial)
  rw [he]
  exact isOpen_iInter_of_finite fun i => ho i.val

local instance pointsTop {K : Type u} [Field K] [TopologicalSpace K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology K G.X

section Characters
variable {F : Type u} [Field F] (E : Type u) [NormedField E] [Algebra F E]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]

local notation "TE" => Functor.obj (CommGroupScheme.baseChange (baseMap F E)) T
local notation "Λ" => characterLattice TE
local notation "D" => torusDifferential E T
local notation "V" => torusValue E T

open private LocalExp.tangent_fst from Langlands.Endoscopy.Weighted.LocalExponential.TorusValues

omit [IsAffineHom T.toGrp.X.hom] in
private theorem diff_add (χ : Λ) (X Y : Space T.toGrp) : D χ (X + Y) = D χ X + D χ Y := by
  let a := tangentExtension F E T X.toMul
  let b := tangentExtension F E T Y.toMul
  have e : tangentExtension F E T (X + Y).toMul = a * b := by
    unfold a b tangentExtension
    let a₁ := lieKernelMap T.toGrp (Algebra.ofId F E)
    let a₂ := (Lie.kernelBaseChangeEquiv F E T.toGrp E).symm
    exact (congrArg a₂ (a₁.map_mul X.toMul Y.toMul)).trans (a₂.map_mul _ _)
  change (Lie.characterValue χ (tangentExtension F E T (X+Y).toMul).val).val.snd = _
  rw [e, Subgroup.coe_mul, CocharacterDatum.characterValue_mul, Units.val_mul,
    TrivSqZeroExt.snd_mul, LocalExp.tangent_fst, LocalExp.tangent_fst, one_smul,
    MulOpposite.op_one, one_smul, add_comm]
  rfl

omit [IsAffineHom T.toGrp.X.hom] in
private theorem value_mul (χ : Λ) (x y : rationalPoints T.toGrp) : V χ (x*y) = V χ x * V χ y := by
  unfold torusValue
  rw [map_mul, map_mul, CocharacterDatum.characterValue_mul]
  rfl

omit [IsAffineHom T.toGrp.X.hom] in
private theorem value_eq (χ : Λ) (t : rationalPoints T.toGrp) :
    V χ t = ((pointValue (T := TE) (rationalBaseChangePoint F E T
      (MatrixRepresentation.rationalAffinePoint t)) χ).toMul : E) := by
  have h : rationalCoeffEquiv E (baseChanged F E T.toGrp) (rationalExtend F E T.toGrp t) =
      rationalBaseChangePoint F E T (MatrixRepresentation.rationalAffinePoint t) := by
    apply (Lie.affineBaseChangeEquiv F E T.toGrp E).injective
    rw [affineBaseChangeEquiv_rationalBaseChangePoint]
    have h' (v : rationalPoints (baseChanged F E T.toGrp)) :
        Lie.affineBaseChangeEquiv F E T.toGrp E (rationalCoeffEquiv E _ v) =
          baseChangeCoeffEquiv F E T.toGrp v := by
      apply Over.OverMorphism.ext
      rw [Lie.affineBaseChangeEquiv_left, rationalCoeffEquiv_left, baseChangeCoeffEquiv_left]
    rw [h', baseChangeCoeffEquiv_rationalExtend]
    have e : rationalCoeffEquiv F T.toGrp t = MatrixRepresentation.rationalAffinePoint t := by
      apply Over.OverMorphism.ext
      rw [rationalCoeffEquiv_left]
      exact (Category.id_comp _).symm
    rw [← e]
    rfl
  unfold torusValue
  rw [h]
  rfl

variable [TopologicalSpace F] [IsTopologicalRing F] (he : IsInducing (algebraMap F E))
  (ht : IsSplitTorus (baseChanged F E T.toGrp))

include he ht in
private theorem continuous_diff (χ : Λ) : Continuous (D χ) := by
  have : IsModuleTopology F (Space T.toGrp) := ⟨rfl⟩
  refine continuous_iff_continuousAt.mpr fun x => ?_
  exact (TorusExponential.character_limits E T he ht (𝓝 x)
    (fun _ r => r.kernelDifferential F) (fun _ r => r.kernelDifferential F x)
    (fun ψ => D ψ) (fun ψ => D ψ x) (fun _ r ψ _ hv =>
      ⟨TorusExponential.differential_action E T r ψ hv,
        TorusExponential.differential_action E T r ψ hv x⟩)).mp
    (fun _ r => (IsModuleTopology.continuous_of_linearMap (r.kernelDifferential F)).tendsto x) χ

include he ht in
omit [IsTopologicalRing F] in
private theorem value_limit {J : Type*} (l : Filter J) (f : J → rationalPoints T.toGrp)
    (g : rationalPoints T.toGrp) :
    (∀ n (r : MatrixRepresentation T.toGrp (Fin n)), Tendsto
      (fun j => (r.rationalMatrix (f j)).val) l (𝓝 (r.rationalMatrix g).val)) ↔
    ∀ ψ, Tendsto (fun j => V ψ (f j)) l (𝓝 (V ψ g)) :=
  TorusExponential.character_limits E T he ht l _ _ _ _ (fun _ r ψ _ hv =>
    ⟨fun j => TorusExponential.point_action E T r ψ hv (f j),
      TorusExponential.point_action E T r ψ hv g⟩)

include he ht in
omit [IsTopologicalRing F] in
private theorem continuous_value (χ : Λ) : Continuous (V χ) := by
  refine continuous_iff_continuousAt.mpr fun g => (value_limit E T he ht (𝓝 g) id g).mp ?_ χ
  intro n r
  exact tendsto_entries.mpr fun i j => (r.continuous_rationalMatrix_entry i j).tendsto g

variable [IsUltrametricDist E] {R : ℝ} (hr : 0 < R) (hr1 : R < 1)

include he ht hr in
private theorem open_diff : IsOpen {x : Space T.toGrp | ∀ χ, ‖D χ x‖ < R} := by
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite (K := E) (T := TE) ht).2
  refine all_open (fun x χ => ‖D χ x‖ < R) (fun χ =>
    isOpen_lt (continuous_diff E T he ht χ).norm continuous_const) ?_ ?_
  · intro x
    change ‖tangentValue (T := TE) (tangentExtension F E T x.toMul) 0‖ < R
    rwa [map_zero, norm_zero]
  · intro x a b ha hb
    change ‖tangentValue (T := TE) (tangentExtension F E T x.toMul) (a-b)‖ < R
    rw [map_sub, sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_neg]
    exact max_lt ha hb

include he ht hr hr1 in
omit [IsTopologicalRing F] in
private theorem small_values : {g : rationalPoints T.toGrp | ∀ χ, ‖V χ g - 1‖ < R} ∈ 𝓝 1 := by
  have := (TorusSurjectionIsogenySection.characterLattice_free_finite (K := E) (T := TE) ht).2
  refine IsOpen.mem_nhds (all_open (fun g χ => ‖V χ g - 1‖ < R) (fun χ =>
    isOpen_lt ((continuous_value E T he ht χ).sub continuous_const).norm continuous_const) ?_ ?_) ?_
  · intro g
    rw [value_eq, map_zero]
    simpa using hr
  · intro g a b ha hb
    rw [value_eq] at ha hb ⊢
    rw [map_sub, toMul_sub, Units.val_div_eq_div_val]
    exact (norm_div_sub_one (hb.trans hr1)).trans_lt (max_lt ha hb)
  · intro χ
    rw [torusValue, map_one, map_one, CocharacterDatum.characterValue_one]
    simpa using hr
end Characters

section Spectral
variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    [IsUltrametricDist F] [NonarchimedeanRing F]
    (E : Type u) [NormedField E] [NormedAlgebra F E] [IsUltrametricDist E]
    [CompleteSpace E] [CharZero E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom T.toGrp.X.hom]
    (ht : IsSplitTorus (baseChanged F E T.toGrp))
    {K : Type u} [NormedField K] [NormedAlgebra F K] [IsAlgClosed K] [IsUltrametricDist K]
    (emb : E →ₐ[F] K) (hi : ∀ x, ‖emb x‖ = ‖x‖)
    {p : ℕ} [Fact p.Prime] (hp : ‖(p : F)‖ < 1)
    {R : ℝ} (hr : 0 < R) (hr1 : R < 1) (hrp : R ^ (p-1) = ‖(p : F)‖)

local notation "D" => torusDifferential E T
local notation "V" => torusValue E T
local notation "L" => Space T.toGrp
local notation "G" => rationalPoints T.toGrp

include ht emb hi hp hr hr1 hrp

omit [NonarchimedeanRing F] [IsUltrametricDist E] [CompleteSpace E] [CharZero E] in
private theorem forward (x : L) (hx : ∀ χ, ‖D χ x‖ < R)
    (n) (ρ : MatrixRepresentation T.toGrp (Fin n)) :
    ∃ y, HasSum (fun m : ℕ => (m.factorial : F)⁻¹ • (ρ.kernelDifferential F x)^m) y ∧
      Tendsto (fun m : ℕ => ((p : F)^m)⁻¹ • (y^(p^m) - 1)) atTop
        (𝓝 (ρ.kernelDifferential F x)) := by
  have hf := factorial_bound (norm_nat_lt_one hp) hr hr1.le hrp
  apply forward_spectral (E := K) hr hr1.le hf hp
  intro t h
  rw [← Matrix.charpoly_map] at h
  obtain ⟨χ, rfl⟩ := root_tangentExtension (T := T) ht ρ x.toMul emb t h
  rw [hi]
  exact hx χ

omit [NonarchimedeanRing F] [IsUltrametricDist E] [CompleteSpace E] [CharZero E] in
private theorem inverse (g : G) (hg : ∀ χ, ‖V χ g - 1‖ < R) :
    ∃ x : L, IsLieExponential T.toGrp x g := by
  have hf := factorial_bound (norm_nat_lt_one hp) hr hr1.le hrp
  have inv (n) (ρ : MatrixRepresentation T.toGrp (Fin n)) :=
    inverse_spectral (E := K) hr hr1.le hf hp (ρ.rationalMatrix g).val (by
      intro z hz
      obtain ⟨χ,hχ⟩ := root_pointExtension (T := T) ht ρ g emb (z+1) (root_add_one hz)
      have h := hg χ
      rw [value_eq, ← hi, map_sub, map_one, ← hχ, add_sub_cancel_right] at h
      exact h)
  have htend : Tendsto (fun m : ℕ => (p : F)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
  have hn (m : ℕ) : (p : F)^m ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hl (n) (ρ : MatrixRepresentation T.toGrp (Fin n)) : ∃ x,
      Tendsto (fun m : ℕ => ((p : F)^m)⁻¹ • ((ρ.rationalMatrix (g^(p^m))).val - 1))
        atTop (𝓝 x) := by
    obtain ⟨x,_,hx,_⟩ := inv n ρ
    exact ⟨x, by simpa only [map_pow, Units.val_pow_eq_pow_val] using hx⟩
  obtain ⟨x,hx⟩ := exists_tangent_limit (fun m => g^(p^m)) _ htend hn hl
  simp only [map_pow, Units.val_pow_eq_pow_val] at hx
  refine ⟨x, fun n ρ => ?_⟩
  obtain ⟨y,hy,hlim,_⟩ := inv n ρ
  rw [tendsto_nhds_unique (hx n ρ) hlim]
  exact hy

open scoped Matrix.Norms.Operator in
set_option maxHeartbeats 2000000 in
private theorem of_splitting [LocallyOfFiniteType T.toGrp.X.hom] (he : IsInducing (algebraMap F E)) :
    ∃ e : SubgroupExp L G, ∀ x ∈ e.src, IsLieExponential T.toGrp x (e.f x) := by
  let U : AddSubgroup L := {
    carrier := {x | ∀ χ, ‖D χ x‖ < R}
    zero_mem' := by
      intro χ
      have h := diff_add E T χ 0 0
      rw [zero_add] at h
      have h : 0 = D χ 0 := add_left_cancel ((add_zero _).trans h)
      rw [← h, norm_zero]
      exact hr
    add_mem' := fun {x y} hx hy χ => by
      rw [diff_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hx χ) (hy χ))
    neg_mem' := by
      intro x hx χ
      have h := diff_add E T χ 0 0
      rw [zero_add] at h
      have h : 0 = D χ 0 := add_left_cancel ((add_zero _).trans h)
      have ha := diff_add E T χ (-x) x
      rw [neg_add_cancel, ← h] at ha
      rw [eq_neg_of_add_eq_zero_left ha.symm, norm_neg]
      exact hx χ }
  have fw (x : L) (hx : x ∈ U) := forward E T ht emb hi hp hr hr1 hrp x hx
  have ex (x : L) (hx : x ∈ U) : ∃! g, IsLieExponential T.toGrp x g := by
    apply exists_rational_exp
    intro n ρ
    obtain ⟨y, hy, _⟩ := fw x hx n ρ
    exact hy.summable
  classical
  let f : L → G := fun x => if h : x ∈ U then (ex x h).choose else 1
  have gf (x : L) (hx : x ∈ U) : IsLieExponential T.toGrp x (f x) := by
    rw [show f x = (ex x hx).choose by simp [f,hx]]
    exact (ex x hx).choose_spec.1
  have lim (x : L) (hx : x ∈ U) (g : G) (hg : IsLieExponential T.toGrp x g) (n)
      (ρ : MatrixRepresentation T.toGrp (Fin n)) :
      Tendsto (fun m : ℕ => ((p : F)^m)⁻¹ • ((ρ.rationalMatrix g).val^(p^m) - 1)) atTop
        (𝓝 (ρ.kernelDifferential F x)) := by
    obtain ⟨y,hy,h⟩ := fw x hx n ρ
    rwa [hy.unique (hg n ρ)] at h
  have hf := factorial_bound (norm_nat_lt_one hp) hr hr1.le hrp
  have hv : ‖(p : E)‖ = ‖(p : F)‖ := by
    rw [← map_natCast (algebraMap F E), norm_algebraMap']
  have hp' := hv.trans_lt hp
  have graph := TorusExponential.exp_iff E T he ht
  have scalar (x : L) (hx : x ∈ U) (χ) : V χ (f x) = exp (D χ x) := by
    have hs := (graph x _).mp (gf x hx) χ
    exact hs.unique (hasSum_root_exp hp' (TorusExponential.radius_of_hasSum hp' hs))
  refine ⟨⟨U, f, open_diff E T he ht hr, ?_, ?_, ?_, ?_⟩, gf⟩
  · intro x hx y hy
    apply (ex (x+y) (U.add_mem hx hy)).unique (gf _ (U.add_mem hx hy))
    apply (graph _ _).mpr
    intro χ
    rw [value_mul, scalar x hx, scalar y hy, ← exp_add_of_mem_ball
      (mem_exp_ball hr hr1.le hf (hx χ)) (mem_exp_ball hr hr1.le hf (hy χ)), ← diff_add,
      ← scalar _ (U.add_mem hx hy)]
    exact (graph _ _).mp (gf _ (U.add_mem hx hy)) χ
  · intro x hx y hy hxy
    apply tangent_ext
    intro n ρ
    have h := lim x hx _ (gf x hx) n ρ
    rw [hxy] at h
    exact tendsto_nhds_unique h (lim y hy _ (gf y hy) n ρ)
  · intro x hx
    have hc := (value_limit E T he ht (𝓝[(U : Set L)] x) f (f x)).mpr (fun χ => by
      rw [scalar x hx]
      have ha := (analyticAt_exp_of_mem_ball (D χ x) (mem_exp_ball hr hr1.le hf (hx χ))).continuousAt
      have hc' : Tendsto (fun y : L => exp (D χ y)) (𝓝[(U : Set L)] x) (𝓝 (exp (D χ x))) :=
        (ha.tendsto.comp ((continuous_diff E T he ht χ).tendsto x)).mono_left nhdsWithin_le_nhds
      exact hc'.congr' (eventually_mem_nhdsWithin.mono fun y hy => (scalar y hy χ).symm))
    obtain ⟨n,ρ,hρ⟩ := affineLinearEmbeddingStatement F T.toGrp inferInstance inferInstance
    apply (ρ.isClosedEmbedding_rationalMatrix hρ).isEmbedding.tendsto_nhds_iff.mpr
    let : CompleteSpace (Matrix (Fin n) (Fin n) F) := FiniteDimensional.complete F _
    exact Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr (hc n ρ)
  · refine Filter.mem_of_superset (small_values E T he ht hr hr1) ?_
    intro g hg
    obtain ⟨x,hx⟩ := inverse E T ht emb hi hp hr hr1 hrp g hg
    have hu : x ∈ U := by
      intro χ
      have h := TorusExponential.radius_of_hasSum hp' ((graph _ _).mp hx χ)
      rw [hv, ← hrp] at h
      exact lt_of_not_ge fun hn => h.not_ge (pow_le_pow_left₀ hr.le hn _)
    exact ⟨x, hu, (ex x hu).unique (gf x hu) hx⟩
end Spectral

open LocalGalois in
/-- The local graph on a torus needs no prime bound. -/
theorem exists_chart {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {Z : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom Z.X.hom]
    [LocallyOfFiniteType Z.X.hom] (hz : IsTorus Z) :
    ∃ e : SubgroupExp (Space Z) (rationalPoints Z),
      ∀ x ∈ e.src, IsLieExponential Z x (e.f x) := by
  let := hz.isCommMonObj
  let T : CommGroupScheme (Spec (CommRingCat.of F)) := ⟨Z⟩
  obtain ⟨E, _, _, hfin, hgal, ht⟩ := torusFiniteGaloisSplitting F Z hz
  let emb : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := local_nonarchimedean F
  let := spectralNorm.normedField F E
  let := spectralNorm.normedAlgebra F E
  let : IsUltrametricDist E := IsUltrametricDist.of_normedAlgebra F
  let : CompleteSpace E := FiniteDimensional.complete F E
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let := spectralNorm.normedField F (AlgebraicClosure F)
  let := spectralNorm.normedAlgebra F (AlgebraicClosure F)
  let : IsUltrametricDist (AlgebraicClosure F) := IsUltrametricDist.of_normedAlgebra F
  have hi (x : E) : ‖emb x‖ = ‖x‖ := by
    change spectralNorm F _ (emb x) = spectralNorm F _ x
    unfold spectralNorm
    rw [minpoly.algHom_eq emb emb.injective]
  obtain ⟨R, hr, hr1, hrp⟩ := exists_radius F
  exact of_splitting E T ht emb hi (residue_norm_lt_one F) hr hr1 hrp
    (TorusExponential.embedding (continuous_algebraMap F E))

end TorusChart
end Langlands.Endoscopy.Weighted.RationalLie
