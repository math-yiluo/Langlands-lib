import Langlands.Analysis.SeveralComplex.CartanCube.Transport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeSheafSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation

/-! # Coherence of transported sheaves of modules

For a holomorphic chart `c : HolChart P σ` and a coherent sheaf of modules `M` over the scalar
holomorphic functions on the complex points of `P`, the transported sheaf `c.T M` is coherent
over the chart domain `c.Y` in the sense of `Coherent`. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.SeveralComplex.CartanCube

open TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Cohomology.ArtinComparison _root_.AlgebraicGeometry
open Stacks.SheafOfModules (res resR res_res res_smul res_sum resR_resR)

section FreeCoord

universe u v w

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C} {S : Sheaf J RingCat.{u}}
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

open Stacks.SheafOfModules (freeCoord freeCoord_map) in
/-- A linear relation `∑ dₖ • gₖ|_A = w|_A` among restrictions of sections of a sheaf of modules
`K` mapping to a free sheaf gives the same relation among the coordinates of the images. -/
lemma freeCoord_sum_restrict {ι' : Type u} [Fintype ι'] [DecidableEq ι'] {n : ℕ}
    {K : SheafOfModules.{u} S} (ι : K ⟶ SheafOfModules.free (R := S) ι') {A B D : C} (g₁ : A ⟶ B) (fi : B ⟶ D)
    (g : Fin n → ToType (K.val.obj (op D))) (w : ToType (K.val.obj (op B)))
    (d : Fin n → ToType (S.obj.obj (op A)))
    (hd : ∑ k, d k • K.val.restrictₛₗ (g₁ ≫ fi).op (g k) = K.val.restrictₛₗ g₁.op w)
    (j : ι') :
    ∑ k, d k * S.obj.map (g₁ ≫ fi).op (freeCoord (op D) (ι.val.app (op D) (g k)) j) =
      S.obj.map g₁.op (freeCoord (op B) (ι.val.app (op B) w) j) := by
  calc ∑ k, d k * S.obj.map (g₁ ≫ fi).op (freeCoord (op D) (ι.val.app (op D) (g k)) j)
      = ∑ k, d k * freeCoord (op A)
          (ι.val.app (op A) (K.val.restrictₛₗ (g₁ ≫ fi).op (g k))) j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← freeCoord_map, ← PresheafOfModules.naturality_apply]
        rfl
    _ = freeCoord (op A)
          (ι.val.app (op A) (∑ k, d k • K.val.restrictₛₗ (g₁ ≫ fi).op (g k))) j := by
        simp only [freeCoord, map_sum, map_smul]
        rfl
    _ = S.obj.map g₁.op (freeCoord (op B) (ι.val.app (op B) w) j) := by
        rw [hd, ← freeCoord_map, ← PresheafOfModules.naturality_apply]
        rfl

end FreeCoord

section CoordsOver

variable {X : TopCat.{0}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}} {U₀ : Opens X}

open Stacks.SheafOfModules (freeCoord_freeMk coordsOver ofCoordsOver) in
/-- `freeCoord_sum_restrict` for sheaves of modules on an open subset `U₀` of a space, with the
coordinates read in the original sheaf of rings. -/
lemma coordsOver_sum_restrict {ι' : Type} [Fintype ι'] [DecidableEq ι'] {n : ℕ}
    {K : SheafOfModules.{0} (R.over U₀)} (ι : K ⟶ SheafOfModules.free (R := R.over U₀) ι')
    {A B D : Over U₀} (g₁ : A ⟶ B) (fi : B ⟶ D)
    (g : Fin n → ToType (K.val.obj (op D))) (w : ToType (K.val.obj (op B)))
    (d : Fin n → ToType ((R.over U₀).obj.obj (op A)))
    (hd : ∑ k, d k • K.val.restrictₛₗ (g₁ ≫ fi).op (g k) = K.val.restrictₛₗ g₁.op w)
    (cB : ι' → ToType (R.obj.obj (op B.left))) (hw : ι.val.app (op B) w = ofCoordsOver B cB)
    (j : ι') :
    ∑ k, (show ToType (R.obj.obj (op A.left)) from d k) *
        resR R (g₁.left ≫ fi.left) (coordsOver D (ι.val.app (op D) (g k)) j) =
      resR R g₁.left (cB j) := by
  have h1 := freeCoord_sum_restrict ι g₁ fi g w d hd j
  rw [hw] at h1
  exact h1.trans (congrArg _ (congrFun (freeCoord_freeMk (S := R.over U₀) (op B) cB) j))

end CoordsOver

namespace HolChart

variable {P : Over (Spec (.of ℂ))} {σ : Type} [Fintype σ] (c : HolChart P σ)
  {M : SheafOfModules.{0} (holR P)}

/-- Local generators of `M` over an open set `W₀` of complex points restrict to generators of the
transported sheaf over any open subset `U` of the chart domain with `c.Φ U ≤ W₀`. -/
theorem generates_T {W₀ : Opens (complexPoints P)} {n : ℕ} (s : Fin n → M.val.obj (op W₀))
    (hs : Stacks.SheafOfModules.GeneratesLocally (Opens.grothendieckTopology (complexPoints P))
      M.val s)
    {U : Opens (σ → ℂ)} (hUY : U ≤ c.Y) (hU : c.Φ U ≤ W₀) :
    Generates (c.T M) (fun i => M.val.map (homOfLE hU).op (s i)) := by
  intro V hV t x hx
  obtain ⟨S, hS, hgen⟩ := hs (c.Φ V) (homOfLE ((c.Φ_mono hV).trans hU)) t
  obtain ⟨W, g, hSg, hyW⟩ := hS (c.toFun x) (c.toFun_mem_Φ hx (hUY (hV hx)))
  obtain ⟨a, ha⟩ := hgen W g hSg
  have hle : c.Φ (V ⊓ c.Ψ W) ≤ W := (c.Φ_inf_Ψ_le V W).trans inf_le_left
  have hWY : V ⊓ c.Ψ W ≤ c.Y := inf_le_left.trans (hV.trans hUY)
  let k := homOfLE hle
  let b : Fin n → (holR P).obj.obj (op (c.Φ (V ⊓ c.Ψ W))) :=
    fun i => (holR P).obj.map k.op (a i)
  refine ⟨V ⊓ c.Ψ W, inf_le_left, ⟨hx, hUY (hV hx), hyW⟩, fun i => c.ρInv hWY (b i), ?_⟩
  have e1 : ∀ i, c.ρR (V ⊓ c.Ψ W) (c.ρInv hWY (b i)) = b i := fun i => c.ρ_ρInv hWY (b i)
  have ha' : ∑ i, a i • res M (g ≫ homOfLE ((c.Φ_mono hV).trans hU)) (s i) = res M g t := ha
  change res M (homOfLE (c.Φ_mono inf_le_left)) t = ∑ i, c.ρR (V ⊓ c.Ψ W)
    (c.ρInv hWY (b i)) • res M (homOfLE (c.Φ_mono (inf_le_left.trans hV)))
      (res M (homOfLE hU) (s i))
  rw [show res M (homOfLE (c.Φ_mono inf_le_left)) t = res M k (res M g t)
    from (res_res M g k t).symm, ← ha', res_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [res_smul, e1, res_res, res_res]
  rfl

/-- A sheaf of modules of finite type transports to a locally finitely generated sheaf over the
chart domain. -/
theorem locFinGen_T [M.IsFiniteType] : LocFinGen (c.T M) c.Y := by
  obtain ⟨I, U, hU, hgen⟩ :=
    (Stacks.SheafOfModules.isFiniteTypeSections_of_isFiniteType M).exists_generators
  intro x hx
  obtain ⟨W, f, hf, hyW⟩ := hU ⊤ (c.toFun x) trivial
  obtain ⟨i, ⟨g⟩⟩ := (Sieve.mem_ofObjects_iff _ _).1 hf
  obtain ⟨n, s, hs⟩ := hgen i
  exact ⟨c.Ψ (U i), c.Ψ_le_Y _, ⟨hx, g.le hyW⟩, n, _,
    c.generates_T s hs (c.Ψ_le_Y _) (c.Φ_Ψ_le _)⟩

/-- In the transported sheaf, the relations of `ν` over `V ≤ U` are the families whose transports
are relations of `ν` in `M`. -/
lemma mem_relSub_T_iff {U V : Opens (σ → ℂ)} (hVU : V ≤ U) {m : ℕ} (ν : Fin m → (c.T M).M U)
    (a : Fin m → (stdHol (σ → ℂ)).sec V) :
    a ∈ relSub (c.T M) ν V ↔
      ∑ i, c.ρR V (a i) • res M (homOfLE (c.Φ_mono hVU)) (ν i) = 0 :=
  mem_relSub_iff (c.T M) ν hVU a

section Kernel

open Stacks.SheafOfModules (freeToOver ofCoordsOver coordsOver freeCoord freeMk res_zero
  freeToOver_app_ofCoordsOver ofCoordsOver_coordsOver ofCoords coords coords_map coords_ofCoords
  freeToOver_app_ofCoords exists_kernel_section freeCoord_map freeCoord_freeMk)

variable [M.IsCoherent]

/-- The relation sheaf of finitely many sections of a coherent sheaf, transported along the
chart, is locally finitely generated over every open subset of the chart domain. -/
theorem locFinGen_rel_T {U : Opens (σ → ℂ)} (hUY : U ≤ c.Y) {m : ℕ}
    (ν : Fin m → (c.T M).M U) : LocFinGen (rel (c.T M) ν) U := by
  classical
  let U₀ := c.Φ U
  let ν₀ : Fin m → ToType (M.val.obj (op U₀)) := ν
  let φ := freeToOver M (U := U₀) ν₀
  have hK : (kernel φ).IsFiniteType :=
    SheafOfModules.IsCoherent.kernel_isFiniteType (M := M) U₀ (Fin m) inferInstance φ
  obtain ⟨I, V, hV, hgen⟩ :=
    (Stacks.SheafOfModules.isFiniteTypeSections_of_isFiniteType (kernel φ)).exists_generators
  intro x hx
  obtain ⟨W, f, hf, hyW⟩ := hV (Over.mk (𝟙 U₀)) (c.toFun x) (c.toFun_mem_Φ hx (hUY hx))
  rw [Sieve.overEquiv_iff] at hf
  obtain ⟨i, ⟨h⟩⟩ := (Sieve.mem_ofObjects_iff _ _).1 hf
  have hWi : W ≤ (V i).left := h.left.le
  obtain ⟨n, g, hg⟩ := hgen i
  -- sections of the kernel are relations of `ν₀`
  have hker : ∀ (V' : Over U₀) (z : ToType ((kernel φ).val.obj (op V'))),
      ∑ j, coordsOver V' ((kernel.ι φ).val.app (op V') z) j • res M V'.hom (ν₀ j) = 0 := by
    intro V' z
    rw [← freeToOver_app_ofCoordsOver, ofCoordsOver_coordsOver]
    have h1 := congrArg (fun q : kernel φ ⟶ M.over U₀ => q.val.app (op V') z) (kernel.condition φ)
    exact h1
  let U' := U ⊓ c.Ψ W
  have hU'U : U' ≤ U := inf_le_left
  have hU'Y : U' ≤ c.Y := hU'U.trans hUY
  have hU'W : c.Φ U' ≤ (V i).left := ((c.Φ_inf_Ψ_le U W).trans inf_le_left).trans hWi
  let gc : Fin n → Fin m → ToType ((holR P).obj.obj (op (V i).left)) := fun k =>
    coordsOver (V i) ((kernel.ι φ).val.app (op (V i)) (g k))
  let a' : Fin n → Fin m → (stdHol (σ → ℂ)).sec U' := fun k j =>
    c.ρInv hU'Y (resR (holR P) (homOfLE hU'W) (gc k j))
  have hρa' : ∀ k j, c.ρR U' (a' k j) = resR (holR P) (homOfLE hU'W) (gc k j) :=
    fun k j => c.ρ_ρInv hU'Y _
  have ha'mem : ∀ k, a' k ∈ relSub (c.T M) ν U' := by
    intro k
    rw [c.mem_relSub_T_iff hU'U]
    have h1 := congrArg (res M (homOfLE hU'W)) (hker (V i) (g k))
    rw [res_sum, res_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hρa', res_smul, res_res]
    rfl
  refine ⟨U', hU'U, ⟨hx, hUY hx, hyW⟩, n, fun k => relMk (c.T M) ν (a' k) (ha'mem k), ?_⟩
  intro V' hV' s x' hx'
  have hV'Y : V' ≤ c.Y := hV'.trans hU'Y
  have hV'U : V' ≤ U := hV'.trans hU'U
  let a : Fin m → (stdHol (σ → ℂ)).sec V' := relVal (c.T M) ν V' s
  have hrel : ∑ j, c.ρR V' (a j) • res M (homOfLE (c.Φ_mono hV'U)) (ν j) = 0 :=
    (c.mem_relSub_T_iff hV'U ν a).1 (relVal_mem _ _ _ s)
  let fo : c.Φ V' ⟶ U₀ := homOfLE (c.Φ_mono hV'U)
  let ca : Fin m → ToType ((holR P).obj.obj (op (c.Φ V'))) := fun j => c.ρR V' (a j)
  have h0 : φ.val.app (op (Over.mk fo)) (ofCoords fo ca) = 0 := by
    rw [freeToOver_app_ofCoords]
    exact hrel
  obtain ⟨w, hw⟩ := exists_kernel_section φ (op (Over.mk fo)) _ h0
  have hV'i : c.Φ V' ≤ (V i).left := (c.Φ_mono hV').trans hU'W
  let fi : Over.mk fo ⟶ V i := Over.homMk (homOfLE hV'i) rfl
  obtain ⟨S, hS, hSg⟩ := hg (Over.mk fo) fi w
  obtain ⟨W₁, f₁, hf₁, hyW₁⟩ := hS (c.toFun x') (c.toFun_mem_Φ hx' (hV'Y hx'))
  rw [Sieve.overEquiv_iff] at hf₁
  obtain ⟨d, hd⟩ := hSg _ _ hf₁
  let dW : Fin n → ToType ((holR P).obj.obj (op W₁)) := fun k => d k
  have key : ∀ j, ∑ k, dW k * resR (holR P) (f₁ ≫ homOfLE hV'i) (gc k j) =
      resR (holR P) f₁ (ca j) := fun j =>
    coordsOver_sum_restrict (kernel.ι φ) (Over.homMk f₁ rfl : Over.mk (f₁ ≫ fo) ⟶ _)
      fi g w d hd ca hw j
  have hW'1 : c.Φ (V' ⊓ c.Ψ W₁) ≤ W₁ := (c.Φ_inf_Ψ_le V' W₁).trans inf_le_left
  have hW'V' : V' ⊓ c.Ψ W₁ ≤ V' := inf_le_left
  have hW'Y : V' ⊓ c.Ψ W₁ ≤ c.Y := hW'V'.trans hV'Y
  let b : Fin n → (stdHol (σ → ℂ)).sec (V' ⊓ c.Ψ W₁) := fun k =>
    c.ρInv hW'Y (resR (holR P) (homOfLE hW'1) (dW k))
  refine ⟨V' ⊓ c.Ψ W₁, hW'V', ⟨hx', hV'Y hx', hyW₁⟩, b, ?_⟩
  have resR_sum_mul : ∀ {A B : Opens (complexPoints P)} (q : B ⟶ A)
      (u v : Fin n → ToType ((holR P).obj.obj (op A))),
      resR (holR P) q (∑ k, u k * v k) = ∑ k, resR (holR P) q (u k) * resR (holR P) q (v k) := by
    intro A B q u v
    simp only [resR, map_sum, map_mul]
  rw [rel_eq_sum_iff]
  intro j
  simp only [relVal_res_apply, relVal_relMk]
  have fin : resR (holR P) (homOfLE (c.Φ_mono hW'V')) (ca j) =
      ∑ k, resR (holR P) (homOfLE hW'1) (dW k) *
        resR (holR P) (homOfLE (c.Φ_mono (hW'V'.trans hV'))) (c.ρR U' (a' k j)) := by
    have h1 := congrArg (resR (holR P) (homOfLE hW'1)) (key j)
    rw [resR_sum_mul, resR_resR] at h1
    simp only [hρa', resR_resR] at h1 ⊢
    exact h1.symm
  have hb : ∀ k, c.ρ _ (b k) = resR (holR P) (homOfLE hW'1) (dW k) := fun k => c.ρ_ρInv hW'Y _
  apply (c.ρ_bijective hW'Y).1
  rw [map_sum]
  simp only [map_mul, ← c.ρ_resAlg, hb]
  exact fin

/-- The transport of a coherent sheaf of modules along a holomorphic chart is coherent over the
chart domain. -/
theorem coherent_T : Coherent (c.T M) c.Y :=
  have : M.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType
  ⟨c.locFinGen_T, fun _ hU _ ν => c.locFinGen_rel_T hU ν⟩

end Kernel

end HolChart

end Langlands.Analysis.SeveralComplex.CartanCube
