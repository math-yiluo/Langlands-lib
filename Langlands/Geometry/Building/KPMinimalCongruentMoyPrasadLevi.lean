import Langlands.Geometry.Building.KPLocalMoyPrasadIntersectionLevi
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.Geometry.Building.KPLocalMoyPrasadGroupPropertiesProof

/-! # Levi intersection, Iwahori factorization and root intersection for `G(K)ᵐᶜ_{x,r}`

For a family `Zf` of subgroups of `Z(K)` whose groups `moyPrasadWith Zf x r` are the set
products `U_{Φ⁺(-mu),x,r} · j(Zf r) · U_{Φ⁺(mu),x,r}` for every generic cocharacter `mu`,
the Levi intersection (KP Lemma 8.5.19) and the Iwahori factorization of these groups follow
from the uniqueness of Levi decompositions. For the minimal congruent torus filtration such a
product cover holds at positive depth (`minimalCongruentMoyPrasad_eq_negative_image_positive`).
Depth zero reduces to the standard groups. The root intersection follows from the standard one,
since `G(K)ᵐᶜ_{x,r} ⊆ G(K)_{x,r}`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building.MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H)

section With

variable (Zf : ℝ≥0 → Subgroup (rationalPoints B.centralizer.Z))

/-- The filtration span of a set of relative roots lies in `moyPrasadWith Zf x r`. -/
theorem rootFiltrationSpan_le_moyPrasadWith (x : B.Apartment) {Ψ : Set (characterLattice B.S)}
    (hΨ : Ψ ⊆ relativeRoots B.i) (r : ℝ≥0) :
    B.rootFiltrationSpan x Ψ r ≤ B.moyPrasadWith Zf x r :=
  iSup₂_le fun b hb => B.filtration_le_moyPrasadWith Zf x ⟨b, hΨ hb⟩ r

/-- `j(Zf r) ⊔ U_{Φ⁰(ν),x,r}` lies in `M_ν`. -/
theorem leviFiltrationWith_le_pairingLeviSpan (x : B.Apartment) (r : ℝ≥0) (ν : V B.S) :
    B.torusImageWith Zf r ⊔ B.rootFiltrationSpan x (B.zeroPairingRoots ν) r ≤
      B.pairingLeviSpan ν :=
  sup_le_sup (Subgroup.map_le_range _ _) (B.rootFiltrationSpan_le_rootGroupSpan x _ r)

/-- `j(Zf r) ⊔ U_{Φ⁰(ν),x,r}` lies in `moyPrasadWith Zf x r`. -/
theorem leviFiltrationWith_le_moyPrasadWith (x : B.Apartment) (r : ℝ≥0) (ν : V B.S) :
    B.torusImageWith Zf r ⊔ B.rootFiltrationSpan x (B.zeroPairingRoots ν) r ≤
      B.moyPrasadWith Zf x r :=
  sup_le (B.torusImageWith_le_moyPrasadWith Zf x r)
    (B.rootFiltrationSpan_le_moyPrasadWith Zf x (fun _ hb => hb.1) r)

/-- **Regrouping a sign product.** If `mu` refines the signs of `ν` and
`g = u · j(z) · v` with `u ∈ U_{Φ⁺(-mu),x,r}`, `z ∈ Zf r` and `v ∈ U_{Φ⁺(mu),x,r}`, then
`g = n' · m · n` with `n' ∈ U_{Φ⁻(ν),x,r}`, `m ∈ j(Zf r) ⊔ U_{Φ⁰(ν),x,r}` and
`n ∈ U_{Φ⁺(ν),x,r}`. -/
theorem exists_levi_mul_of_mul_with (x : B.Apartment) (r : ℝ≥0) (ν : V B.S)
    (mu : cocharacterLattice B.S)
    (hpos : ∀ b ∈ relativeRoots B.i, 0 < eval B.S b ν → 0 < latticePairing B.S b mu)
    (hneg : ∀ b ∈ relativeRoots B.i, eval B.S b ν < 0 → latticePairing B.S b mu < 0)
    {u v : rationalPoints H} {z : rationalPoints B.centralizer.Z}
    (hu : u ∈ B.rootFiltrationSpan x (positiveRelativeRoots B.i (-mu)) r)
    (hz : z ∈ Zf r)
    (hv : v ∈ B.rootFiltrationSpan x (positiveRelativeRoots B.i mu) r) :
    ∃ n' ∈ B.rootFiltrationSpan x (B.negativePairingRoots ν) r,
      ∃ m ∈ B.torusImageWith Zf r ⊔ B.rootFiltrationSpan x (B.zeroPairingRoots ν) r,
        ∃ n ∈ B.rootFiltrationSpan x (B.positivePairingRoots ν) r,
          u * rationalPoints.map B.centralizer.j z * v = n' * m * n := by
  set Ψp := B.zeroPairingRoots ν ∩ positiveRelativeRoots B.i mu with hΨp
  set Ψn := B.zeroPairingRoots ν ∩ positiveRelativeRoots B.i (-mu) with hΨn
  have hsplitp : positiveRelativeRoots B.i mu = Ψp ∪ B.positivePairingRoots ν := by
    ext b
    constructor
    · intro hb
      rcases lt_trichotomy (eval B.S b ν) 0 with h | h | h
      · exact absurd hb.2 (not_lt.2 (hneg b hb.1 h).le)
      · exact Or.inl ⟨⟨hb.1, h⟩, hb⟩
      · exact Or.inr ⟨hb.1, h⟩
    · rintro (hb | hb)
      · exact hb.2
      · exact ⟨hb.1, hpos b hb.1 hb.2⟩
  have hsplitn : positiveRelativeRoots B.i (-mu) = B.negativePairingRoots ν ∪ Ψn := by
    ext b
    constructor
    · intro hb
      have hb2 : latticePairing B.S b mu < 0 := by
        have := hb.2
        rw [map_neg] at this
        omega
      rcases lt_trichotomy (eval B.S b ν) 0 with h | h | h
      · exact Or.inl ⟨hb.1, h⟩
      · exact Or.inr ⟨⟨hb.1, h⟩, hb⟩
      · exact absurd hb2 (not_lt.2 (hpos b hb.1 h).le)
    · rintro (hb | hb)
      · refine ⟨hb.1, ?_⟩
        rw [map_neg]
        have := hneg b hb.1 hb.2
        omega
      · exact hb.2
  have hr : (0 : ℝ) ≤ r := r.coe_nonneg
  have hv' : v ∈ ((B.rootFiltrationSpan x Ψp r ⊔
      B.rootFiltrationSpan x (B.positivePairingRoots ν) r : Subgroup (rationalPoints H)) :
        Set (rationalPoints H)) := by
    rw [← rootFiltrationSpan_union, ← hsplitp]
    exact hv
  rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _
    (B.zeroPairing_le_normalizer_positive x hr ν Set.inter_subset_left)] at hv'
  obtain ⟨h, hh, n, hn, rfl⟩ := hv'
  have hu' : u ∈ ((B.rootFiltrationSpan x (B.negativePairingRoots ν) r ⊔
      B.rootFiltrationSpan x Ψn r : Subgroup (rationalPoints H)) :
        Set (rationalPoints H)) := by
    rw [← rootFiltrationSpan_union, ← hsplitn]
    exact hu
  rw [Subgroup.coe_mul_of_right_le_normalizer_left _ _
    (B.zeroPairing_le_normalizer_negative x hr ν Set.inter_subset_left)] at hu'
  obtain ⟨n', hn', h', hh', rfl⟩ := hu'
  refine ⟨n', hn', h' * rationalPoints.map B.centralizer.j z * h, ?_, n, hn, ?_⟩
  · refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
    · exact Subgroup.mem_sup_right
        (B.rootFiltrationSpan_mono x Set.inter_subset_left r hh')
    · exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem _ hz)
    · exact Subgroup.mem_sup_right
        (B.rootFiltrationSpan_mono x Set.inter_subset_left r hh)
  · simp only [mul_assoc]

/-- The regrouped decomposition of an element of `moyPrasadWith Zf x r` from a sign product
cover of that group. -/
theorem exists_levi_mul_of_productCover_with (x : B.Apartment) (r : ℝ≥0)
    (hPC : ∀ mu : cocharacterLattice B.S, IsGenericCocharacter B.i mu →
      (B.moyPrasadWith Zf x r : Set (rationalPoints H)) =
        (B.rootFiltrationSpan x (positiveRelativeRoots B.i (-mu)) r :
            Set (rationalPoints H)) *
          (B.torusImageWith Zf r : Set (rationalPoints H)) *
            (B.rootFiltrationSpan x (positiveRelativeRoots B.i mu) r :
              Set (rationalPoints H)))
    (ν : V B.S) :
    ∃ lam : cocharacterLattice B.S, (∀ b ∈ relativeRoots B.i,
      (0 < latticePairing B.S b lam ↔ 0 < eval B.S b ν) ∧
        (latticePairing B.S b lam < 0 ↔ eval B.S b ν < 0)) ∧
      ∀ g ∈ B.moyPrasadWith Zf x r,
        ∃ n' ∈ B.rootFiltrationSpan x (B.negativePairingRoots ν) r,
          ∃ m ∈ B.torusImageWith Zf r ⊔ B.rootFiltrationSpan x (B.zeroPairingRoots ν) r,
            ∃ n ∈ B.rootFiltrationSpan x (B.positivePairingRoots ν) r, g = n' * m * n := by
  obtain ⟨lam, mu, hmu, hsign⟩ := B.exists_sign_and_generic ν
  refine ⟨lam, fun b hb => ⟨(hsign b hb).1, (hsign b hb).2.1⟩, fun g hg => ?_⟩
  have hg' : g ∈ (B.moyPrasadWith Zf x r : Set (rationalPoints H)) := hg
  rw [hPC mu hmu] at hg'
  obtain ⟨_, ⟨u, hu, w, hw, rfl⟩, v, hv, rfl⟩ := hg'
  obtain ⟨z, hz, rfl⟩ := hw
  exact B.exists_levi_mul_of_mul_with Zf x r ν mu (fun b hb => (hsign b hb).2.2.1)
    (fun b hb => (hsign b hb).2.2.2) hu hz hv

/-- **Levi intersection from a sign product cover** (KP Lemma 8.5.19 for a supplied torus
filtration): `M_ν ∩ moyPrasadWith Zf x r = j(Zf r) ⊔ U_{Φ⁰(ν),x,r}`. -/
theorem leviIntersectionWith_of_productCover (x : B.Apartment) (r : ℝ≥0)
    (hPC : ∀ mu : cocharacterLattice B.S, IsGenericCocharacter B.i mu →
      (B.moyPrasadWith Zf x r : Set (rationalPoints H)) =
        (B.rootFiltrationSpan x (positiveRelativeRoots B.i (-mu)) r :
            Set (rationalPoints H)) *
          (B.torusImageWith Zf r : Set (rationalPoints H)) *
            (B.rootFiltrationSpan x (positiveRelativeRoots B.i mu) r :
              Set (rationalPoints H)))
    (ν : V B.S) :
    B.pairingLeviSpan ν ⊓ B.moyPrasadWith Zf x r =
      B.torusImageWith Zf r ⊔ B.rootFiltrationSpan x (B.zeroPairingRoots ν) r := by
  apply le_antisymm
  · rintro g ⟨hgM, hg⟩
    obtain ⟨lam, hlam, hdec⟩ := B.exists_levi_mul_of_productCover_with Zf x r hPC ν
    obtain ⟨n', hn', m₀, hm₀, n, hn, heq⟩ := hdec _ hg
    have h := B.levi_eq_of_mul_eq_mul ν lam hlam (Subgroup.one_mem _)
      (B.rootFiltrationSpan_le_rootGroupSpan x _ r hn') hgM
      (B.leviFiltrationWith_le_pairingLeviSpan Zf x r ν hm₀) (Subgroup.one_mem _)
      (B.rootFiltrationSpan_le_rootGroupSpan x _ r hn)
      (by rw [one_mul, mul_one]; exact heq)
    rw [h.2.1]
    exact hm₀
  · exact le_inf (B.leviFiltrationWith_le_pairingLeviSpan Zf x r ν)
      (B.leviFiltrationWith_le_moyPrasadWith Zf x r ν)

/-- **Iwahori factorization from a sign product cover**: if `v' · m · v` lies in
`moyPrasadWith Zf x r` with `v' ∈ U⁻(ν)`, `m ∈ M_ν` and `v ∈ U⁺(ν)`, so does each factor. -/
theorem iwahoriFactorizationWith_of_productCover (x : B.Apartment) (r : ℝ≥0)
    (hPC : ∀ mu : cocharacterLattice B.S, IsGenericCocharacter B.i mu →
      (B.moyPrasadWith Zf x r : Set (rationalPoints H)) =
        (B.rootFiltrationSpan x (positiveRelativeRoots B.i (-mu)) r :
            Set (rationalPoints H)) *
          (B.torusImageWith Zf r : Set (rationalPoints H)) *
            (B.rootFiltrationSpan x (positiveRelativeRoots B.i mu) r :
              Set (rationalPoints H)))
    (ν : V B.S) (v' : rationalPoints H) (hv' : v' ∈ B.rootGroupSpan (B.negativePairingRoots ν))
    (m : rationalPoints H) (hm : m ∈ B.pairingLeviSpan ν)
    (v : rationalPoints H) (hv : v ∈ B.rootGroupSpan (B.positivePairingRoots ν))
    (hg : v' * m * v ∈ B.moyPrasadWith Zf x r) :
    v' ∈ B.moyPrasadWith Zf x r ∧ m ∈ B.moyPrasadWith Zf x r ∧
      v ∈ B.moyPrasadWith Zf x r := by
  obtain ⟨lam, hlam, hdec⟩ := B.exists_levi_mul_of_productCover_with Zf x r hPC ν
  obtain ⟨n', hn', m₀, hm₀, n, hn, heq⟩ := hdec _ hg
  have h := B.levi_eq_of_mul_eq_mul ν lam hlam hv'
    (B.rootFiltrationSpan_le_rootGroupSpan x _ r hn') hm
    (B.leviFiltrationWith_le_pairingLeviSpan Zf x r ν hm₀) hv
    (B.rootFiltrationSpan_le_rootGroupSpan x _ r hn) heq
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ⟨B.rootFiltrationSpan_le_moyPrasadWith Zf x (fun _ hb => hb.1) r hn',
    B.leviFiltrationWith_le_moyPrasadWith Zf x r ν hm₀,
    B.rootFiltrationSpan_le_moyPrasadWith Zf x (fun _ hb => hb.1) r hn⟩

end With

variable (hT : IsTorus B.centralizer.Z)

/-- The minimal congruent torus image at depth zero is the standard one. -/
theorem torusImageWith_minimalCongruentTorusFiltration_zero :
    B.torusImageWith (B.minimalCongruentTorusFiltration hT) 0 = B.centralizerTorusImage hT 0 := by
  change (B.minimalCongruentTorusFiltration hT 0).map (rationalPoints.map B.centralizer.j) =
    (B.centralizerTorusFiltration hT 0).map (rationalPoints.map B.centralizer.j)
  rw [B.minimalCongruentTorusFiltration_zero hT]

/-- **Levi intersection for `G(K)ᵐᶜ_{x,r}`** (KP Lemma 8.5.19 for the minimal congruent
torus filtration): `M_ν ∩ G(K)ᵐᶜ_{x,r} = j(Z(K)ᵐᶜ_r) ⊔ U_{Φ⁰(ν),x,r}`. -/
theorem minimalCongruentMoyPrasad_leviIntersection (ν : V B.S) (x : B.Apartment) (r : ℝ≥0) :
    B.pairingLeviSpan ν ⊓ B.minimalCongruentMoyPrasad hT x r =
      B.torusImageWith (B.minimalCongruentTorusFiltration hT) r ⊔
        B.rootFiltrationSpan x (B.zeroPairingRoots ν) r := by
  rcases eq_zero_or_pos r with rfl | hr
  · rw [B.minimalCongruentMoyPrasad_zero hT, B.torusImageWith_minimalCongruentTorusFiltration_zero]
    obtain ⟨-, -, -, -, -, hLevi, -, -⟩ := localMoyPrasadGroupProperties F H B hT
    exact hLevi ν x 0
  · exact B.leviIntersectionWith_of_productCover (B.minimalCongruentTorusFiltration hT) x r
      (fun mu hmu => B.minimalCongruentMoyPrasad_eq_negative_image_positive hT x r hr mu hmu) ν

/-- **Iwahori factorization for `G(K)ᵐᶜ_{x,r}`, `r > 0`.** -/
theorem minimalCongruentMoyPrasad_iwahoriFactorization (ν : V B.S) (x : B.Apartment)
    (r : ℝ≥0) (hr : 0 < r)
    (v' : rationalPoints H) (hv' : v' ∈ B.rootGroupSpan (B.negativePairingRoots ν))
    (m : rationalPoints H) (hm : m ∈ B.pairingLeviSpan ν)
    (v : rationalPoints H) (hv : v ∈ B.rootGroupSpan (B.positivePairingRoots ν))
    (hg : v' * m * v ∈ B.minimalCongruentMoyPrasad hT x r) :
    v' ∈ B.minimalCongruentMoyPrasad hT x r ∧ m ∈ B.minimalCongruentMoyPrasad hT x r ∧
      v ∈ B.minimalCongruentMoyPrasad hT x r :=
  B.iwahoriFactorizationWith_of_productCover (B.minimalCongruentTorusFiltration hT) x r
    (fun mu hmu => B.minimalCongruentMoyPrasad_eq_negative_image_positive hT x r hr mu hmu)
    ν v' hv' m hm v hv hg

/-- **Root intersection for `G(K)ᵐᶜ_{x,r}`**: for a closed set `Ψ` of relative roots in an
open half-space, `U_Ψ ∩ G(K)ᵐᶜ_{x,r} = ⟨U_{b,x,r} | b ∈ Ψ⟩`. It follows from the standard
root intersection, since `G(K)ᵐᶜ_{x,r} ⊆ G(K)_{x,r}`. -/
theorem minimalCongruentMoyPrasad_rootIntersection (Ψ : Set (characterLattice B.S))
    (ν : V B.S) (hΨ : B.IsClosedRootSet Ψ) (hpos : ∀ b ∈ Ψ, 0 < eval B.S b ν)
    (x : B.Apartment) (r : ℝ≥0) :
    B.rootGroupSpan Ψ ⊓ B.minimalCongruentMoyPrasad hT x r = B.rootFiltrationSpan x Ψ r := by
  obtain ⟨-, -, -, hRoot, -, -, -, -⟩ := localMoyPrasadGroupProperties F H B hT
  apply le_antisymm
  · rw [← hRoot Ψ ν hΨ hpos x r]
    exact inf_le_inf_left _ (B.minimalCongruentMoyPrasad_le_moyPrasad hT x r)
  · exact le_inf (B.rootFiltrationSpan_le_rootGroupSpan x Ψ r)
      (B.rootFiltrationSpan_le_moyPrasadWith _ x hΨ.1 r)

end Langlands.Geometry.Building.MaximalUnramified.BuildingData
